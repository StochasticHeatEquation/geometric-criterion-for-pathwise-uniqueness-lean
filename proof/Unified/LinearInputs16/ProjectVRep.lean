import Unified.LinearInputs16.ProjectAllRead

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Topology
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16.Project
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {f : Input Ω}
    (Q : VSpatial →L[ℝ] VSpatial)

def vparam (f : Input Ω) : (ℝ≥0 × Ω) × ℝ → Space :=
  fun p => f p.1.1 p.1.2 p.2

/-- One jointly predictable representative of Q applied to the spatial L²
section. No measurability assumption on the representative is made. -/
theorem vrep_exists (hp : Tail.Pred F f) :
    ∃ g : Input Ω, Tail.Pred F g ∧
      ∀ s ω, g s ω =ᵐ[volume] Q (sectionLp (vparam f) (s,ω)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hf : Measurable (vparam f) := hp
  have hh := Q.continuous.comp_stronglyMeasurable (sectionLp_meas hf)
  obtain ⟨V,hV,he⟩ := jointVersion2 hh
  refine ⟨fun s ω y => V ((s,ω),y), hV,fun s ω => he (s,ω)⟩

open Classical in
def vrep (f : Input Ω) : Input Ω :=
  if h : Tail.Pred F f then (vrep_exists Q h).choose else 0

theorem vrep_pred (hp : Tail.Pred F f) : Tail.Pred F (vrep (F:=F) Q f) := by
  rw [vrep,dif_pos hp]
  exact (vrep_exists Q hp).choose_spec.1

theorem vrep_ae (hp : Tail.Pred F f) (s : ℝ≥0) (ω : Ω) :
    vrep (F:=F) Q f s ω =ᵐ[volume] Q (sectionLp (vparam f) (s,ω)) := by
  rw [vrep,dif_pos hp]
  exact (vrep_exists Q hp).choose_spec.2 s ω

theorem vrep_section_mem (hp : Tail.Pred F f) (s : ℝ≥0) (ω : Ω) :
    MemLp (vrep (F:=F) Q f s ω) 2 volume :=
  (Lp.memLp _).ae_eq (vrep_ae Q hp s ω).symm

theorem vrep_toLp (hp : Tail.Pred F f) (s : ℝ≥0) (ω : Ω) :
    (vrep_section_mem Q hp s ω).toLp _ = Q (sectionLp (vparam f) (s,ω)) :=
  Lp.ext ((vrep_section_mem Q hp s ω).coeFn_toLp.trans (vrep_ae Q hp s ω))

theorem vrep_section_bound (hp : Tail.Pred F f)
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (s : ℝ≥0) (ω : Ω) :
    (∫⁻ y, ‖vrep (F:=F) Q f s ω y‖ₑ ^ 2) ≤ ∫⁻ y, ‖f s ω y‖ₑ ^ 2 := by
  have he : (∫⁻ y, ‖vrep (F:=F) Q f s ω y‖ₑ ^ 2) =
      ∫⁻ y, ‖Q (sectionLp (vparam f) (s,ω)) y‖ₑ ^ 2 := by
    apply lintegral_congr_ae
    filter_upwards [vrep_ae Q hp s ω] with y hy
    rw [hy]
  rw [he,spatial_sq_vec]
  refine (pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.mpr (hQ _)) 2).trans ?_
  by_cases h : MemLp (fun y => f s ω y) 2 volume
  · rw [sectionLp_good (f:=vparam f) (z:=(s,ω)) h, ← spatial_sq_vec]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [h.coeFn_toLp] with y hy
    change ‖h.toLp _ y‖ₑ ^ 2 = _
    rw [hy]
  · rw [sectionLp_bad (f:=vparam f) (z:=(s,ω)) h]
    simp

theorem vrep_cost (hp : Tail.Pred F f)
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (T : ℝ≥0) (ω : Ω) :
    (∫⁻ p, ‖slice (vrep (F:=F) Q f) ω p‖ₑ ^ 2 ∂Clock.spaceTime T) ≤
      ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T := by
  rw [Clock.spaceTime, lintegral_prod _ ((slice_meas (show Tail.Pred F _ from vrep_pred Q hp) ω).eNorm.pow_const _).aemeasurable,
    lintegral_prod _ ((slice_meas (show Tail.Pred F _ from hp) ω).eNorm.pow_const _).aemeasurable]
  exact lintegral_mono fun s => vrep_section_bound Q hp hQ s.toNNReal ω

theorem vrep_inputL2 (h : InputL2 P F T f)
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) : InputL2 P F T (vrep (F:=F) Q f) := by
  have hp := vrep_pred Q h.pred
  refine ⟨hp,?_⟩
  filter_upwards [h.mem] with ω hw
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (slice_meas (show Tail.Pred F _ from hp) ω).aestronglyMeasurable]
  have hf := (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hw.aestronglyMeasurable).mp hw
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] at hf ⊢
  exact (vrep_cost Q h.pred hQ T ω).trans_lt hf

theorem vgood_section_ae (h : InputL2 P F T f) :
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


end Unified.LinearInputs16.Project
#print axioms Unified.LinearInputs16.Project.vrep_inputL2
#print axioms Unified.LinearInputs16.Project.vrep_toLp
#print axioms Unified.LinearInputs16.Project.vgood_section_ae
