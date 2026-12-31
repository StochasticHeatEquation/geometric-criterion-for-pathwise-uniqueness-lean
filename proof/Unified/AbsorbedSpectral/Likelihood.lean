import Unified.AbsorbedSpectral.Base

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace Unified.AbsorbedSpectral

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L d : Ω → ℝ} {C e ε : ℝ}

/-- Actual likelihood change and Cauchy–Schwarz on the tested event. -/
theorem likelihood_event (mL : Measurable L) (pL : ∀ a, 0 ≤ L a)
    (hL : MemLp L 2 P) {S : Set Ω} (hS : MeasurableSet S)
    (hC : ∫ a, L a ^ (2:ℕ) ∂P ≤ C) :
    (P.withDensity (fun a => ENNReal.ofReal (L a))).real S ≤
      Real.sqrt (C * P.real S) := by
  have hi : MemLp L (ENNReal.ofReal (2:ℝ)) (P.restrict S) := by
    simpa using hL.mono_measure Measure.restrict_le_self
  have h1 : MemLp (fun _ : Ω => (1:ℝ)) (ENNReal.ofReal (2:ℝ)) (P.restrict S) :=
    memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=P.restrict S)
    (show (2:ℝ).HolderConjugate 2 from by norm_num [Real.holderConjugate_iff])
    (ae_of_all _ pL) (ae_of_all _ fun _ => zero_le_one) hi h1
  simp only [mul_one,Real.rpow_two,Real.one_rpow,integral_const,smul_eq_mul,mul_one] at h
  rw [show (1:ℝ)/2=1/2 by rfl,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at h
  have hi2 : Integrable (fun a => L a ^ (2:ℕ)) P :=
    (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mp hL
  have hc : (∫ a in S, L a ^ (2:ℕ) ∂P) ≤ C :=
    (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun a => sq_nonneg (L a)) hi2).trans hC
  have hq : (P.withDensity (fun a => ENNReal.ofReal (L a))).real S = ∫ a in S, L a ∂P := by
    rw [withDensity_real_apply (fun a => ENNReal.ofReal (L a)) hS]
    rw [← integral_toReal mL.ennreal_ofReal.aemeasurable.restrict]
    · exact integral_congr_ae (ae_of_all _ fun a => ENNReal.toReal_ofReal (pL a))
    · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [hq]
  refine h.trans ?_
  simp only [measureReal_def,Measure.restrict_apply_univ,one_pow,mul_one] at *
  have hC' : 0 ≤ C := (integral_nonneg (μ:=P) fun a => sq_nonneg (L a)).trans hC
  rw [Real.sqrt_mul hC']
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc) (Real.sqrt_nonneg _)

theorem likelihood_discrepancy (mL : Measurable L) (pL : ∀ a, 0 ≤ L a)
    (hL : MemLp L 2 P) (hC : ∫ a, L a ^ (2:ℕ) ∂P ≤ C)
    (md : Measurable d) (pd : ∀ a, 0 ≤ d a) (id : Integrable d P)
    (he : ∫ a, d a ∂P ≤ e) (hε : 0 < ε) :
    (P.withDensity (fun a => ENNReal.ofReal (L a))).real {a | ε < d a} ≤
      Real.sqrt (C*e/ε) := by
  have hC' : 0 ≤ C := (integral_nonneg fun a => sq_nonneg (L a)).trans hC
  have hS : MeasurableSet {a | ε < d a} := measurableSet_lt measurable_const md
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ pd) id ε
  have hle : P.real {a | ε < d a} ≤ e/ε := by
    apply (le_div_iff₀ hε).mpr
    calc
      _ ≤ P.real {a | ε ≤ d a} * ε :=
        mul_le_mul_of_nonneg_right (measureReal_mono (show {a | ε < d a} ⊆ {a | ε ≤ d a} from fun a ha => le_of_lt (show ε < d a from ha))) hε.le
      _ ≤ e := by rw [mul_comm]; exact mark.trans he
  refine (likelihood_event mL pL hL hS hC).trans (Real.sqrt_le_sqrt ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hle hC'

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.likelihood_event
#print axioms Unified.AbsorbedSpectral.likelihood_discrepancy
