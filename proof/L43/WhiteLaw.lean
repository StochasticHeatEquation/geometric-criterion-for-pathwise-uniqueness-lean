import L43.WhiteNorm

/-! Scalar continuity for the original white noise using local energy
stops. The conull exhaustion is independent of the terminal test. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem scalar_mul (C : Integral P F T) (hu : FieldL2 P F T u) (d : ℝ) :
    ∀ᵐ ω ∂P, C.scalar (fun s ω y => d * u s ω y) T ω = d * C.scalar u T ω := by
  obtain ⟨x,hx⟩ := unit_vector
  have h := C.test _ (embed_l2 hx hu) (d • x)
  have he : coord (d • x) (Unique.embed x u) = fun s ω y => d * u s ω y := by
    funext s ω y
    simp [coord,Unique.embed,real_inner_smul_left,real_inner_smul_right,
      mul_comm,hx]
  have h' := C.test _ (embed_l2 hx hu) x
  rw [he] at h
  rw [coord_embed hx] at h'
  filter_upwards [h,h'] with ω h1 h2
  rw [← h1,← h2,real_inner_smul_left]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem misses (hu : FieldL2 P F T u) :
    Tendsto (fun n => P {ω | liftTime (layer T u n) ω < (T : WithTop ℝ≥0)}) atTop (𝓝 0) := by
  have hm (n) : MeasurableSet {ω | liftTime (layer T u n) ω < (T : WithTop ℝ≥0)} :=
    F.le T _ ((layer_stop hu n).measurableSet_lt T)
  rw [← measure_empty (μ := P)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.empty hm
  filter_upwards [path_finite (hu.sub (zero_field P F T))] with ω hw
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hw
  filter_upwards [eventually_ge_atTop k] with n hn
  refine iff_of_false ?_ (notMem_empty _)
  change ¬liftTime (cut (fun _ => T) (u-0) n) ω < (T : WithTop ℝ≥0)
  rw [cut_eq,show liftTime (fun _ : Ω => T) ω = (T : WithTop ℝ≥0) from rfl]
  intro h
  have h' := (min_lt_iff.mp h).resolve_left (lt_irrefl _)
  obtain ⟨s,hs,hs'⟩ := (energyStop_lt_iff n ω T).mp h'
  exact hk.not_ge ((Nat.cast_le.mpr hn).trans (hs'.le.trans (pathEnergy_mono _ ω hs.le)))

theorem scalar_limit (C : Integral P F T) (ha : ScalarAdapted C)
    (hO : ValidDomain O) (hb : Multiplier F (spatialDomain O) b L)
    (hu : FieldL2 P F T u) (ht : t ≤ T) {fs : ℕ → ℝ → ℝ} (h : BP fs f M) :
    TendstoInMeasure P (fun k => C.scalar (input hO b u t (fs k)) t)
      atTop (C.scalar (input hO b u t f) t) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro z hz
  obtain ⟨n,hn⟩ := ((misses hu).eventually (gt_mem_nhds hz)).exists
  have hs := layer_stop hu n
  have hp := (hu.stopped (zero_field P F T) hs).pred
  have hfin := cut_bound (P:=P) (T:=T) (fun _ => T) n hp (η:=1) one_pos
  have hl := Borel.scalar_fixed C ha
    (fun k => piece_mem hO hb hu hs t ⟨h.meas k,M,h.bound k⟩)
    (piece_mem hO hb hu hs t ⟨h.target,M,h.upper⟩) (piece_limit hO hb hu hs hfin t h)
  rw [tendstoInMeasure_iff_dist] at hl
  have h₁ k := part_at C (analyticRows_dom O hO) (spatialDomain_meas O) (h.meas k)
    (h.bound k) hb hu hs ht
  have h₂ := part_at C (analyticRows_dom O hO) (spatialDomain_meas O) h.target h.upper hb hu hs ht
  have hlim := (tendsto_const_nhds
    (x := P {ω | liftTime (layer T u n) ω < (T : WithTop ℝ≥0)})).add (hl ε hε)
  rw [add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hn)] with k hk
  refine le_trans ?_ (le_of_lt hk)
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [h₁ k,h₂] with ω he he' hw
  rcases lt_or_ge (layer T u n ω) T with hlt|hle
  · exact Or.inl (WithTop.coe_lt_coe.mpr hlt)
  have hω : layer T u n ω = T := le_antisymm (cut_le _ _ _ _) hle
  right
  change ε ≤ dist (C.scalar (piece hO b u t (layer T u n) (fs k)) T ω)
      (C.scalar (piece hO b u t (layer T u n) f) T ω)
  unfold piece
  rw [he hω,he' hω]
  exact hw

def reading (C : Integral P F T) (hO : ValidDomain O) (b u : ScalarField Ω)
    (t : ℝ≥0) (Z : (ℝ → ℝ) → Ω → ℝ) (f : ℝ → ℝ) :=
  Z f + C.scalar (input hO b u t f) t

theorem reading_law (C : Integral P F T) (ha : ScalarAdapted C)
    (hO : ValidDomain O) (hb : Multiplier F (spatialDomain O) b L)
    (hu : FieldL2 P F T u) (ht : t ≤ T) (hZ : KnownRead P F t Z) :
    ReadLaw P (reading C hO b u t Z) := by
  let σ := fun _ : Ω => T
  have hs : IsStoppingTime F (liftTime σ) := isStoppingTime_const F T
  let G := piece hO b u t σ
  have mem {f : ℝ → ℝ} (hf : BTest f) : FieldL2 P F T (G f) := piece_mem hO hb hu hs t hf
  have eq {f : ℝ → ℝ} (hf : BTest f) :
      ∀ᵐ ω ∂P, reading C hO b u t Z f ω = Z f ω + C.scalar (G f) T ω := by
    obtain ⟨hm,_,hM⟩ := hf
    filter_upwards [part_at C (analyticRows_dom O hO) (spatialDomain_meas O) hm hM hb hu hs ht]
      with ω hw using congrArg (Z f ω + ·) (hw rfl).symm
  constructor
  · intro f g hf hg
    have he : G (f+g) - G g = G f := by
      funext s ω y
      exact sub_eq_of_eq_add ((piece_regular hO hb σ u t s ω y).add hf hg)
    have hsub := scalar_sub C (mem (hf.sum hg)) (mem hg)
    rw [he] at hsub
    filter_upwards [hZ.2,eq hf,eq hg,eq (hf.sum hg),hsub] with ω hz h1 h2 h3 h4
    rw [Pi.add_apply,h1,h2,h3,h4,hz.add hf hg]
    ring
  · intro f hf d
    have he : (fun s ω y => d * G f s ω y) = G (fun x => d * f x) := by
      funext s ω y
      exact ((piece_regular hO hb σ u t s ω y).mul hf d).symm
    have hmul := scalar_mul C (mem hf) d
    rw [he] at hmul
    filter_upwards [hZ.2,eq hf,eq (hf.mul d),hmul] with ω hz h1 h2 h3
    rw [h1,h2,h3,hz.mul hf d,mul_add]
  intro fs g M h
  obtain ⟨k,hk,hl⟩ := (scalar_limit C ha hO hb hu ht h).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [hZ.2,hl] with ω hz he
  exact ((hz.limit h).comp hk.tendsto_atTop).add he

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.reading_law
