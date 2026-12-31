import DotBias6.Sampling
import Unified.Local16.Projection

/-! Restricting the original terminal bias to the stopped filtration.
All probability measures used below are constructed from the same martingale. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {σ τ : Ω → WithTop ℝ≥0}

def stopLaw (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :=
  P.withDensity (fun ω => ENNReal.ofReal (stoppedValue Z τ ω))

theorem stop_agree (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (hs : IsStoppingTime F τ)
    (ht : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) {B : Set Ω}
    (hB : MeasurableSet[hs.measurableSpace] B) :
    law P Z T B = stopLaw P Z τ B := by
  have h := (sample_limit hm hc hs T).2
  have he : stoppedProcess Z τ T = stoppedValue Z τ :=
    funext fun ω => stoppedProcess_eq_of_ge (ht ω)
  have hB' : MeasurableSet[((isStoppingTime_const F T).min hs).measurableSpace] B :=
    hs.measurableSpace_mono ((isStoppingTime_const F T).min hs)
      (fun ω => le_min (ht ω) le_rfl) _ hB
  have hset := h.2 B hB'
  have hp : ∀ᵐ ω ∂P, 0 ≤ stoppedProcess Z τ T ω := hn.mono fun _ hω => hω _
  rw [event hm hn le_rfl (hs.measurableSpace_le_of_le_const ht _ hB),← hset,
    ofReal_integral_eq_lintegral_ofReal h.1.integrableOn (ae_restrict_of_ae hp),
    stopLaw,withDensity_apply _ (hs.measurableSpace_le _ hB),he]

theorem stop_probability (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hs : IsStoppingTime F τ) (ht : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) :
    IsProbabilityMeasure (stopLaw P Z τ) := by
  letI : IsProbabilityMeasure (law P Z T) := probability hm hn h0 T
  exact ⟨(stop_agree hm hn hc hs ht MeasurableSet.univ).symm.trans measure_univ⟩

theorem stop_meas [F.IsComplete P] (hm : Martingale Z F P)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (hs : IsStoppingTime F τ)
    (ht : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) :
    Measurable[hs.measurableSpace] (stoppedValue Z τ) := by
  have hr (t) := (sample_limit hm hc hs t).1 inferInstance
  have he : stoppedProcess Z τ T = stoppedValue Z τ :=
    funext fun ω => stoppedProcess_eq_of_ge (ht ω)
  have hf : Measurable[F T] (stoppedValue Z τ) := he ▸ hr T
  intro B hB
  refine ⟨le_iSup F T _ (hf hB),fun t => ?_⟩
  have he' : (stoppedValue Z τ ⁻¹' B) ∩ {ω | τ ω ≤ ↑t} =
      (stoppedProcess Z τ t ⁻¹' B) ∩ {ω | τ ω ≤ ↑t} := by
    ext ω
    by_cases h : τ ω ≤ (t : WithTop ℝ≥0)
    · simp [stoppedValue,h,stoppedProcess_eq_of_ge h]
    · constructor <;> rintro ⟨_,hh⟩ <;> exact (h hh).elim
  rw [he']
  exact (hr t hB).inter (hs t)

theorem stop_transfer [F.IsComplete P] (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (hs : IsStoppingTime F τ) (ht : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0))
    {u : Ω → ℝ} (hu : Measurable[hs.measurableSpace] u) :
    (Integrable u (law P Z T) ↔ Integrable (fun ω => stoppedValue Z τ ω * u ω) P) ∧
    (∫ ω, u ω ∂law P Z T) = ∫ ω, stoppedValue Z τ ω * u ω ∂P := by
  have hm' := hu.mono hs.measurableSpace_le le_rfl
  have hx := (stop_meas hm hc hs ht).mono hs.measurableSpace_le le_rfl
  have he : (law P Z T).map u = (stopLaw P Z τ).map u := by
    ext B hB
    rw [Measure.map_apply hm' hB, Measure.map_apply hm' hB]
    exact stop_agree hm hn hc hs ht (hu hB)
  have hi (M : Measure Ω) : Integrable id (M.map u) ↔ Integrable u M :=
    integrable_map_measure measurable_id.aestronglyMeasurable hm'.aemeasurable
  have hv (M : Measure Ω) : (∫ x, id x ∂M.map u) = ∫ ω, u ω ∂M :=
    integral_map hm'.aemeasurable measurable_id.aestronglyMeasurable
  have hf : ∀ᵐ ω ∂P, ENNReal.ofReal (stoppedValue Z τ ω) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have heq : (fun ω => (ENNReal.ofReal (stoppedValue Z τ ω)).toReal • u ω)
      =ᵐ[P] (fun ω => stoppedValue Z τ ω * u ω) := by
    filter_upwards [hn] with ω h
    rw [smul_eq_mul,ENNReal.toReal_ofReal (show 0 ≤ stoppedValue Z τ ω from h _)]
  rw [← hi,← hv,he,hi,hv,stopLaw,integrable_withDensity_iff_integrable_smul'
    hx.ennreal_ofReal hf, integral_withDensity_eq_integral_toReal_smul hx.ennreal_ofReal hf]
  exact ⟨integrable_congr heq,integral_congr_ae heq⟩

/-- The reciprocal term is harmless even on trajectories whose likelihood dies. -/
theorem ratio_bound [F.IsComplete P] (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ)
    (hst : σ ≤ τ) (hT : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) :
    let U := fun ω => stoppedValue Z σ ω / stoppedValue Z τ ω
    Integrable U (law P Z T) ∧ (∫ ω, U ω ∂law P Z T) ≤ 1 := by
  intro U
  have hsT (ω) := (hst ω).trans (hT ω)
  have hx := (stop_meas hm hc hs hsT).mono (hs.measurableSpace_mono ht hst) le_rfl
  have hy := stop_meas hm hc ht hT
  have hu : Measurable[ht.measurableSpace] U := hx.div hy
  have h := stop_transfer hm hn hc ht hT hu
  obtain ⟨hi,hmean⟩ := mean_at_stop hm hc hs hsT
  let V := fun ω => stoppedValue Z τ ω * U ω
  have hv : Measurable V := (hy.mul hu).mono ht.measurableSpace_le le_rfl
  have hb : ∀ᵐ ω ∂P, 0 ≤ V ω ∧ V ω ≤ stoppedValue Z σ ω := by
    filter_upwards [hn] with ω hw
    have hp : 0 ≤ stoppedValue Z σ ω := hw _
    by_cases h' : stoppedValue Z τ ω = 0
    · simp [V,h',hp]
    · simp [V,U,mul_div_cancel₀ _ h',hp]
  have hi' : Integrable V P := hi.mono' hv.aestronglyMeasurable (hb.mono fun ω hω => by
    rw [Real.norm_eq_abs,abs_of_nonneg hω.1]
    exact hω.2)
  refine ⟨h.1.mpr hi',h.2.trans_le ((integral_mono_ae hi' hi (hb.mono fun _ h => h.2)).trans ?_)⟩
  rw [hmean,integral_congr_ae (show Z 0 =ᵐ[P] fun _ => (1:ℝ) from h0)]
  simp

#print axioms stop_agree
#print axioms stop_transfer
#print axioms ratio_bound
end DotBias6
