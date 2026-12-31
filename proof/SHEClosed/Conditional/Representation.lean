module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import SHEClosed.Conditional.PathRecovery

/-! Path recovery, r1986, 18fb9f052e99a61acfba9a4222d2652071663594.
Use limits of finite-measure coordinates to construct positive linear
functionals on all compactly supported tests. Escape of mass is allowed
here, as exact mass recovery is a separate step. -/

@[expose] public section
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal CompactlySupported Topology ENNReal
namespace SHEClosed.Conditional
noncomputable section

variable {ι : Type*}

/-- Uniform density on compactly supported tests suffices. -/
def DenseTests (F : ι → C_c(ℝ, ℝ)) : Prop :=
  ∀ g : C_c(ℝ, ℝ), ∀ ε : ℝ, 0 < ε → ∃ i, ∀ x, |g x - F i x| ≤ ε

private theorem integral_dist_bound (μ : FiniteMeasure ℝ) {f g : C_c(ℝ, ℝ)}
    {ε : ℝ} (h : ∀ x, |f x - g x| ≤ ε) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε * μ.toMeasure.real univ := by
  rw [dist_eq_norm, ← integral_sub f.integrable g.integrable]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => h x)

theorem DenseTests.separates {F : ι → C_c(ℝ, ℝ)} (hd : DenseTests F)
    (μ ν : FiniteMeasure ℝ) (he : ∀ i, (∫ x, F i x ∂μ) = ∫ x, F i x ∂ν) :
    μ = ν := by
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let B := μ.toMeasure.real univ + ν.toMeasure.real univ + 1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨i,hi⟩ := hd g (ε / B) (div_pos hε hB)
  have h₁ := integral_dist_bound μ hi
  have h₂ := integral_dist_bound ν hi
  rw [← he i, dist_comm] at h₂
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← mul_add, zero_add]
  exact (mul_le_mul_of_nonneg_left (show μ.toMeasure.real univ + ν.toMeasure.real univ ≤ B
    from le_add_of_nonneg_right zero_le_one) (div_pos hε hB).le).trans_eq
      (div_mul_cancel₀ _ hB.ne')

private theorem converge_tests {F : ι → C_c(ℝ, ℝ)} (hd : DenseTests F)
    (μ : ℕ → FiniteMeasure ℝ) {m : ℝ} {y : ι → ℝ}
    (hm : Tendsto (fun n => (μ n).toMeasure.real univ) atTop (𝓝 m))
    (hy : ∀ i, Tendsto (fun n => ∫ x, F i x ∂μ n) atTop (𝓝 (y i)))
    (g : C_c(ℝ, ℝ)) :
    ∃ a, Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let B := |m| + 1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨i,hi⟩ := hd g (ε / 4 / B) (by positivity)
  have hb : ∀ᶠ n in atTop, dist (∫ x, g x ∂μ n) (y i) < ε / 2 := by
    filter_upwards [hm.eventually (gt_mem_nhds (show m < B from
      (le_abs_self m).trans_lt (lt_add_one _))),
      (Metric.tendsto_nhds.mp (hy i)) (ε / 4) (by positivity)] with n hn hn'
    have he := (integral_dist_bound (μ n) hi).trans
      (mul_le_mul_of_nonneg_left hn.le (by positivity))
    rw [div_mul_cancel₀ _ hB.ne'] at he
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt he hn').trans_eq (by ring))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  refine ⟨N, fun k hk l hl => ?_⟩
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add (hN k hk) (hN l hl)).trans_eq
    (add_halves ε))

private theorem represent_limit {F : ι → C_c(ℝ, ℝ)} (hd : DenseTests F)
    (μ : ℕ → FiniteMeasure ℝ) {m : ℝ} {y : ι → ℝ}
    (hm : Tendsto (fun n => (μ n).toMeasure.real univ) atTop (𝓝 m))
    (hy : ∀ i, Tendsto (fun n => ∫ x, F i x ∂μ n) atTop (𝓝 (y i))) :
    ∃ ν : FiniteMeasure ℝ, ν.toMeasure.real univ ≤ m ∧
      ∀ i, (∫ x, F i x ∂ν) = y i := by
  choose L hL using converge_tests hd μ hm hy
  let Λ : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        refine tendsto_nhds_unique (hL (f + g)) (((hL f).add (hL g)).congr ?_)
        exact fun n => (integral_add (μ := (μ n).toMeasure) f.integrable g.integrable).symm
      map_smul' := fun c f => by
        refine tendsto_nhds_unique (hL (c • f)) (((hL f).const_mul c).congr ?_)
        exact fun n => (integral_const_mul (μ := (μ n).toMeasure) c f).symm
      monotone' := fun f g h => le_of_tendsto_of_tendsto (hL f) (hL g)
        (Eventually.of_forall fun n => integral_mono f.integrable g.integrable h) }
  have hm0 : 0 ≤ m := ge_of_tendsto hm (Eventually.of_forall fun _ => measureReal_nonneg)
  have hu : RealRMK.rieszMeasure Λ univ ≤ ENNReal.ofReal m := by
    rw [isOpen_univ.measure_eq_iSup_isCompact]
    refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
    obtain ⟨f,hf,_,hc,hb⟩ := exists_continuous_one_zero_of_isCompact hK
      isClosed_empty (by simp)
    let g : C_c(ℝ, ℝ) := ⟨f,hc⟩
    refine (RealRMK.rieszMeasure_le_of_eq_one Λ (f := g) (fun x => (hb x).1)
      hK hf).trans (ENNReal.ofReal_le_ofReal ?_)
    apply le_of_tendsto_of_tendsto (hL g) hm
    filter_upwards with n
    have h := integral_mono (μ := (μ n).toMeasure) g.integrable (integrable_const (1 : ℝ))
      (fun x => (hb x).2)
    simpa using h
  have hfin := hu.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨RealRMK.rieszMeasure Λ, ⟨hfin⟩⟩, ?_, fun i => ?_⟩
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hm0)
  · exact (RealRMK.integral_rieszMeasure Λ (F i)).trans (tendsto_nhds_unique (hL _) (hy i))

private def coordinates (F : ι → C_c(ℝ, ℝ)) (μ : FiniteMeasure ℝ) : ℝ × (ι → ℝ) :=
  (μ.toMeasure.real univ, fun i => ∫ x, F i x ∂μ)

def Represents (F : ι → C_c(ℝ, ℝ)) (m : ℝ) (y : ι → ℝ) (ν : FiniteMeasure ℝ) : Prop :=
  ν.toMeasure.real univ ≤ m ∧ ∀ i, (∫ x, F i x ∂ν) = y i

variable [Countable ι]

private theorem represent_closure {F : ι → C_c(ℝ, ℝ)} (hd : DenseTests F)
    {m : ℝ} {y : ι → ℝ} (h : (m,y) ∈ closure (range (coordinates F))) :
    ∃! ν, Represents F m y ν := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose μ hμ using hp
  have ht' : Tendsto (fun n => coordinates F (μ n)) atTop (𝓝 (m,y)) :=
    ht.congr (fun n => (hμ n).symm)
  obtain ⟨ν, hν⟩ := represent_limit hd μ (m := m) (y := y) ht'.fst_nhds (tendsto_pi_nhds.mp ht'.snd_nhds)
  exact ⟨ν,hν,fun ξ hξ => hd.separates ξ ν fun i => (hξ.2 i).trans (hν.2 i).symm⟩

/-- Simultaneously represent the current coordinates and all positive-time
left limits. The current measures coincide with the prescribed measures
almost everywhere in time. No weak path regularity is assumed. -/
theorem represent_paths {F : ι → C_c(ℝ, ℝ)} (hd : DenseTests F)
    (v : ℝ≥0 → FiniteMeasure ℝ) (M : ℝ≥0 → ℝ) (Y : ι → ℝ≥0 → ℝ)
    (hm : IsCadlag M) (hy : ∀ i, IsCadlag (Y i))
    (hmv : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), (v s.toNNReal).toMeasure.real univ = M s.toNNReal)
    (hyv : ∀ i, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x, F i x ∂(v s.toNNReal)) = Y i s.toNNReal) :
    ∃ X : ℝ≥0 → FiniteMeasure ℝ,
      (∀ t, Represents F (M t) (fun i => Y i t) (X t)) ∧
      (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), X s.toNNReal = v s.toNNReal) ∧
      ∀ t : ℝ≥0, 0 < t → ∃! ν, Represents F (Function.leftLim M t)
        (fun i => Function.leftLim (Y i) t) ν := by
  let p (t : ℝ≥0) := (M t, fun i => Y i t)
  have hp : IsRightContinuous p := fun t =>
    (hm.isRightContinuous t).prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => (hy i).isRightContinuous t)
  have hmem : ∀ t, p t ∈ closure (range (coordinates F)) := by
    apply right_closed_of_ae hp isClosed_closure
    filter_upwards [hmv, ae_all_iff.mpr hyv] with s hs hs'
    exact subset_closure ⟨v s.toNNReal, Prod.ext hs (funext hs')⟩
  have hex (t : ℝ≥0) := (represent_closure hd (m := M t) (y := fun i => Y i t) (hmem t)).exists
  choose X hX using hex
  refine ⟨X,hX,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hyv] with s hs
    exact hd.separates _ _ fun i => ((hX _).2 i).trans (hs i).symm
  · intro t ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have ht' : Tendsto p (𝓝[<] t)
        (𝓝 (Function.leftLim M t, fun i => Function.leftLim (Y i) t)) :=
      (hm.tendsto_nhdsLT_leftLim t).prodMk_nhds
        (tendsto_pi_nhds.mpr fun i => (hy i).tendsto_nhdsLT_leftLim t)
    exact represent_closure hd (isClosed_closure.mem_of_tendsto ht' (.of_forall hmem))

/-- The countable full-probability intersection. Each test may initially
have its own exceptional set of samples and times. -/
theorem represent_paths_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {F : ι → C_c(ℝ, ℝ)} (hd : DenseTests F)
    (v : Ω → ℝ≥0 → FiniteMeasure ℝ) (M : Ω → ℝ≥0 → ℝ) (Y : Ω → ι → ℝ≥0 → ℝ)
    (hm : ∀ᵐ ω ∂P, IsCadlag (M ω)) (hy : ∀ i, ∀ᵐ ω ∂P, IsCadlag (Y ω i))
    (hmv : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (v ω s.toNNReal).toMeasure.real univ = M ω s.toNNReal)
    (hyv : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x, F i x ∂(v ω s.toNNReal)) = Y ω i s.toNNReal) :
    ∀ᵐ ω ∂P, ∃ X : ℝ≥0 → FiniteMeasure ℝ,
      (∀ t, Represents F (M ω t) (fun i => Y ω i t) (X t)) ∧
      (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), X s.toNNReal = v ω s.toNNReal) ∧
      ∀ t : ℝ≥0, 0 < t → ∃! ν, Represents F (Function.leftLim (M ω) t)
        (fun i => Function.leftLim (Y ω i) t) ν := by
  filter_upwards [hm, ae_all_iff.mpr hy, hmv, ae_all_iff.mpr hyv] with ω h₁ h₂ h₃ h₄
  exact represent_paths hd (v ω) (M ω) (Y ω) h₁ h₂ h₃ h₄

end
end SHEClosed.Conditional
