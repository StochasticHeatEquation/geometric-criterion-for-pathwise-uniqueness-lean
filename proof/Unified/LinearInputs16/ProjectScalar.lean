import Unified.LinearInputs16.ProjectSection

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Topology
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16.Project
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {f : ScalarField Ω}
    (Q : Spatial →L[ℝ] Spatial)

theorem orthogonal_contraction (hi : ∀ x, Q (Q x) = Q x)
    (hs : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫) (x : Spatial) : ‖Q x‖ ≤ ‖x‖ := by
  have hh : ‖Q x‖^2 ≤ ‖x‖ * ‖Q x‖ := by
    calc
      _ = ⟪Q x, Q x⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪x, Q x⟫ := by rw [hs, hi]
      _ ≤ ‖⟪x, Q x⟫‖ := le_abs_self _
      _ ≤ _ := norm_inner_le_norm x (Q x)
  by_cases hz : ‖Q x‖ = 0
  · rw [hz]; positivity
  rw [pow_two] at hh
  exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hh

def param (f : ScalarField Ω) : (ℝ≥0 × Ω) × ℝ → ℝ :=
  fun p => f p.1.1 p.1.2 p.2

/-- One jointly predictable representative of Q applied to the spatial L²
section. No measurability assumption on the representative is made. -/
theorem rep_exists (hp : PredictableField F f) :
    ∃ g : ScalarField Ω, PredictableField F g ∧
      ∀ s ω, g s ω =ᵐ[volume] Q (sectionLp (param f) (s,ω)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hf : Measurable (param f) := hp
  have hh := Q.continuous.comp_stronglyMeasurable (sectionLp_meas hf)
  obtain ⟨V,hV,he⟩ := jointVersion2 hh
  refine ⟨fun s ω y => V ((s,ω),y), hV,fun s ω => he (s,ω)⟩

open Classical in
def rep (f : ScalarField Ω) : ScalarField Ω :=
  if h : PredictableField F f then (rep_exists Q h).choose else 0

theorem rep_pred (hp : PredictableField F f) : PredictableField F (rep (F:=F) Q f) := by
  rw [rep,dif_pos hp]
  exact (rep_exists Q hp).choose_spec.1

theorem rep_ae (hp : PredictableField F f) (s : ℝ≥0) (ω : Ω) :
    rep (F:=F) Q f s ω =ᵐ[volume] Q (sectionLp (param f) (s,ω)) := by
  rw [rep,dif_pos hp]
  exact (rep_exists Q hp).choose_spec.2 s ω

theorem rep_section_mem (hp : PredictableField F f) (s : ℝ≥0) (ω : Ω) :
    MemLp (rep (F:=F) Q f s ω) 2 volume :=
  (Lp.memLp _).ae_eq (rep_ae Q hp s ω).symm

theorem rep_toLp (hp : PredictableField F f) (s : ℝ≥0) (ω : Ω) :
    (rep_section_mem Q hp s ω).toLp _ = Q (sectionLp (param f) (s,ω)) :=
  Lp.ext ((rep_section_mem Q hp s ω).coeFn_toLp.trans (rep_ae Q hp s ω))

theorem spatial_sq (x : Spatial) :
    (∫⁻ y, ‖x y‖ₑ ^ 2) = ‖x‖ₑ ^ 2 := by
  rw [← lp_sq (Lp.stronglyMeasurable x).aestronglyMeasurable,Lp.eNorm_def]

theorem rep_section_bound (hp : PredictableField F f)
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (s : ℝ≥0) (ω : Ω) :
    (∫⁻ y, ‖rep (F:=F) Q f s ω y‖ₑ ^ 2) ≤ ∫⁻ y, ‖f s ω y‖ₑ ^ 2 := by
  have he : (∫⁻ y, ‖rep (F:=F) Q f s ω y‖ₑ ^ 2) =
      ∫⁻ y, ‖Q (sectionLp (param f) (s,ω)) y‖ₑ ^ 2 := by
    apply lintegral_congr_ae
    filter_upwards [rep_ae Q hp s ω] with y hy
    rw [hy]
  rw [he,spatial_sq]
  refine (pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.mpr (hQ _)) 2).trans ?_
  by_cases h : MemLp (fun y => f s ω y) 2 volume
  · rw [sectionLp_good (f:=param f) (z:=(s,ω)) h, ← spatial_sq]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [h.coeFn_toLp] with y hy
    change ‖h.toLp _ y‖ₑ ^ 2 = _
    rw [hy]
  · rw [sectionLp_bad (f:=param f) (z:=(s,ω)) h]
    simp

theorem rep_cost (hp : PredictableField F f)
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (T : ℝ≥0) (ω : Ω) :
    (∫⁻ p, ‖slice (rep (F:=F) Q f) ω p‖ₑ ^ 2 ∂Clock.spaceTime T) ≤
      ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T := by
  rw [Clock.spaceTime, lintegral_prod _ ((slice_meas (show Tail.Pred F _ from rep_pred Q hp) ω).eNorm.pow_const _).aemeasurable,
    lintegral_prod _ ((slice_meas (show Tail.Pred F _ from hp) ω).eNorm.pow_const _).aemeasurable]
  exact lintegral_mono fun s => rep_section_bound Q hp hQ s.toNNReal ω

theorem rep_fieldL2 (h : FieldL2 P F T f)
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) : FieldL2 P F T (rep (F:=F) Q f) := by
  have hp := rep_pred Q h.pred
  refine ⟨hp,?_⟩
  filter_upwards [h.mem] with ω hw
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (slice_meas (show Tail.Pred F _ from hp) ω).aestronglyMeasurable]
  have hf := (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hw.aestronglyMeasurable).mp hw
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] at hf ⊢
  exact (rep_cost Q h.pred hQ T ω).trans_lt hf

theorem good_section_ae (h : FieldL2 P F T f) :
    ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Ioc (0:ℝ) T),
      MemLp (f s.toNNReal ω) 2 volume := by
  filter_upwards [h.mem] with ω hw
  have hf := (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hw.aestronglyMeasurable).mp hw
  have hm := slice_meas (show Tail.Pred F _ from h.pred) ω
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at hf
  rw [Clock.spaceTime,lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable] at hf
  have he : Measurable (fun s : ℝ => ∫⁻ y, ‖f s.toNNReal ω y‖ₑ ^ 2) :=
    (hm.eNorm.pow_const (2:ℕ)).lintegral_prod_right'
  filter_upwards [ae_lt_top he hf.ne] with s hs
  have hp : Measurable (fun y : ℝ => f s.toNNReal ω y) := hm.comp measurable_prodMk_left
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hp.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] using hs

theorem rep_projects (h : FieldL2 P F T f) : Projects P T Q f (rep (F:=F) Q f) := by
  filter_upwards [good_section_ae h] with ω hw
  filter_upwards [hw] with s hs
  refine ⟨hs,rep_section_mem Q h.pred s.toNNReal ω,?_⟩
  rw [rep_toLp Q h.pred, sectionLp_good (f:=param f) (z:=(s.toNNReal,ω)) hs]
  rfl

end Unified.LinearInputs16.Project

#print axioms Unified.LinearInputs16.Project.orthogonal_contraction
#print axioms Unified.LinearInputs16.Project.rep_exists
#print axioms Unified.LinearInputs16.Project.rep_toLp
#print axioms Unified.LinearInputs16.Project.rep_section_bound
#print axioms Unified.LinearInputs16.Project.rep_cost
#print axioms Unified.LinearInputs16.Project.rep_fieldL2
#print axioms Unified.LinearInputs16.Project.rep_projects
