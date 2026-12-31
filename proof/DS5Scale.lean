import Unified.DotTakeover.DS5Detection
import Dot03Bridge.Separation
import Mathlib.Topology.UniformSpace.Pi

/-! From the original finite-scale edit conditions and joint weak convergence
    to the TestGap used by DS5Detection. All labels share the same constants. -/
noncomputable section
open MeasureTheory Set Real Filter Topology Dot03Separation
open scoped Uniformity BoundedContinuousFunction ENNReal
namespace DS5.Detection
set_option maxHeartbeats 1400000

variable {ι I : Type*} {l : Filter ι}
  {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} {V : ∀ n, Ω n → ℝ} {N : ι → ℕ} {d L : ℝ}
  (E : ∀ n, Fin (N n) → Edit (P n) (V n) d L)
  (K : ∀ n, Ω n → I → ℝ)

/-- Uniformity in labels, with exceptional null sets allowed on the original
    unnormalized restrictions. -/
def successfulPairs (l : Filter ι) : Filter ((I → ℝ) × (I → ℝ)) where
  sets := {s | ∀ᶠ n in l, ∀ i, ∀ᵐ x ∂(P n).restrict (E n i).C,
    x ∈ (E n i).plus → (K n ((E n i).T x),K n x) ∈ s}
  univ_sets := Eventually.of_forall fun _ _ => ae_of_all _ fun _ _ => mem_univ _
  sets_of_superset := by
    intro s t hs hst
    change ∀ᶠ n in l, ∀ i, ∀ᵐ x ∂(P n).restrict (E n i).C,
      x ∈ (E n i).plus → (K n ((E n i).T x),K n x) ∈ s at hs
    exact hs.mono fun n hn i => (hn i).mono fun x hx h => hst (hx h)
  inter_sets := by
    intro s t hs ht
    change ∀ᶠ n in l, ∀ i, ∀ᵐ x ∂(P n).restrict (E n i).C,
      x ∈ (E n i).plus → (K n ((E n i).T x),K n x) ∈ s at hs
    change ∀ᶠ n in l, ∀ i, ∀ᵐ x ∂(P n).restrict (E n i).C,
      x ∈ (E n i).plus → (K n ((E n i).T x),K n x) ∈ t at ht
    exact (hs.and ht).mono fun n hn i =>
      ((hn.1 i).and (hn.2 i)).mono fun x hx h => ⟨hx.1 h,hx.2 h⟩

def CoordSmall (l : Filter ι) : Prop :=
  ∀ j : I, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ i,
    ∀ᵐ x ∂(P n).restrict (E n i).C, x ∈ (E n i).plus →
      |K n ((E n i).T x) j - K n x j| < ε

theorem pairs_small (hc : CoordSmall E K l) :
    successfulPairs E K l ≤ 𝓤 (I → ℝ) := by
  rw [Pi.uniformity]
  refine le_iInf fun j => map_le_iff_le_comap.mp ?_
  intro s hs
  obtain ⟨ε,he,hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hs
  change ∀ᶠ n in l, ∀ i, ∀ᵐ x ∂(P n).restrict (E n i).C, x ∈ (E n i).plus →
    (K n ((E n i).T x) j,K n x j) ∈ s
  filter_upwards [hc j ε he] with n hn
  intro i
  filter_upwards [hn i] with x hx
  intro hp
  exact hsub (show dist (K n ((E n i).T x) j) (K n x j) < ε by
    rw [Real.dist_eq]; exact hx hp)

theorem osc_of_coords (hc : CoordSmall E K l) (D : Cube I →ᵇ ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ i, Osc (E n i) (fun x => D (encode (K n x))) ε := by
  have henc : UniformContinuous (encode (I:=I)) :=
    uniformContinuous_pi.mpr fun i =>
      squash_lip.uniformContinuous.comp (Pi.uniformContinuous_proj (fun _ : I => ℝ) i)
  have hd : UniformContinuous (fun y : I → ℝ => D (encode y)) :=
    (CompactSpace.uniformContinuous_of_continuous D.continuous).comp henc
  intro ε hε
  have he : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ 𝓤 ℝ :=
    Metric.uniformity_basis_dist.mem_iff.mpr ⟨ε,hε,Subset.rfl⟩
  have ha : ∀ᶠ n in l, ∀ i, ∀ᵐ x ∂(P n).restrict (E n i).C, x ∈ (E n i).plus →
      dist (D (encode (K n ((E n i).T x)))) (D (encode (K n x))) < ε :=
    pairs_small E K hc (hd he)
  filter_upwards [ha] with n hn
  intro i
  filter_upwards [hn i] with x hx
  intro hp
  simpa only [Real.dist_eq] using (hx hp).le

def lossTest (D : Cube I →ᵇ ℝ) : (ℝ × (I → ℝ)) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => |arctan z.1 - D (encode z.2)|^2)
    (((continuous_arctan.comp continuous_fst).sub
      (D.continuous.comp (encode_cont.comp continuous_snd))).abs.pow 2)
    ((π/2 + ‖D‖)^2) (by
      intro z
      have ha : |arctan z.1| ≤ π/2 :=
        abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
      have hb : |D (encode z.2)| ≤ ‖D‖ := by
        simpa only [Real.norm_eq_abs] using D.norm_coe_le_norm (encode z.2)
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ha hb)) _)

variable [l.NeBot] [∀ n, IsProbabilityMeasure (P n)]
  {Δ : Type*} [MeasurableSpace Δ] {Q : Measure Δ}
  {A : Δ → ℝ} {J : Δ → I → ℝ} {c B m : ℝ}

/-- The limiting expectation is tested only against bounded continuous functions
    of the mass and the driver, as supplied by weak convergence of their joint laws. -/
theorem gap_of_joint_limit [Countable I]
    (hc : 0 < c) (hd : 0 < d) (hl : 0 ≤ L)
    (mv : ∀ n, Measurable (V n)) (pv : ∀ n, ∀ᵐ x ∂P n, 0 ≤ V n x)
    (iv : ∀ n, Integrable (V n) (P n)) (hm : ∀ n, (∫ x, V n x ∂P n) ≤ m)
    (ip : ∀ n, MemLp (Wp (E n)) 2 (P n)) (im : ∀ n, MemLp (Wm (E n)) 2 (P n))
    (bp : ∀ n, lpNorm (Wp (E n)) 2 (P n) ≤ B) (bm : ∀ n, lpNorm (Wm (E n)) 2 (P n) ≤ B)
    (lo : ∀ n, c ≤ ∫ x, Wp (E n) x ∂P n)
    (mk : ∀ n, Measurable (K n)) (small : CoordSmall E K l)
    (joint : ∀ f : (ℝ × (I → ℝ)) →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f (V n x,K n x) ∂P n) l (𝓝 (∫ x, f (A x,J x) ∂Q))) :
    TestGap Q A J := by
  obtain ⟨c₄,h4,sep⟩ := finite_scale_separation (l:=l) P V N E hc hd hl
    mv pv iv hm ip im bp bm lo
  refine ⟨c₄,h4,?_⟩
  intro D
  have h := sep (fun n x => D (encode (K n x))) ‖D‖
    (fun n => D.continuous.measurable.comp (encode_emb.measurable.comp (mk n)))
    (fun n x => by simpa only [Real.norm_eq_abs] using D.norm_coe_le_norm (encode (K n x)))
    (osc_of_coords E K small D)
  exact h.trans_eq (joint (lossTest D)).liminf_eq

#print axioms pairs_small
#print axioms osc_of_coords
#print axioms lossTest
#print axioms gap_of_joint_limit
end DS5.Detection
