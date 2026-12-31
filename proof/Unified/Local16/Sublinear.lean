import Unified.LipClock

/-! Uniform first moment bounds for a stopped sublinear estimate.
The finite right side does not depend on the stopping level. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Unified.Local16.Single

variable {γ : ℝ}

def allowance (C : ℝ≥0∞) (γ : ℝ) := C * (C ^ (1 / (1 - γ) : ℝ)) ^ γ

theorem allowance_finite {C : ℝ≥0∞} (hc : C ≠ ∞) (hγ : 0 ≤ γ) (hg : γ < 1) :
    allowance C γ ≠ ∞ := ENNReal.mul_ne_top hc (ENNReal.rpow_ne_top_of_nonneg hγ
      (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr (sub_pos.mpr hg)).le hc))

theorem sublinear (C x : ℝ≥0∞) (hγ : 0 ≤ γ) (hg : γ < 1) :
    C * x ^ γ ≤ allowance C γ + x := by
  have hp := sub_pos.mpr hg
  rcases le_total x (C ^ (1 / (1 - γ) : ℝ)) with h|h
  · exact (mul_le_mul_right (ENNReal.rpow_le_rpow h hγ) C).trans le_self_add
  have hle := ENNReal.rpow_le_rpow h hp.le
  rw [← ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one] at hle
  refine (mul_le_mul_left hle _).trans ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ hp.le hγ,sub_add_cancel,ENNReal.rpow_one]
  exact le_add_self

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem absorb {C A : ℝ≥0∞} (hc : C ≠ ∞) (hγ : 0 ≤ γ) (hg : γ < 1)
    {f : Ω → ℝ≥0∞} (hf : (∫⁻ ω, f ω ∂P) ≠ ∞)
    (h : (∫⁻ ω, f ω ∂P) ≤ A + C * (∫⁻ ω, f ω ^ γ ∂P)) :
    (∫⁻ ω, f ω ∂P) ≤ 2 * A + allowance (2*C) γ := by
  have hne : 2 * C ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hc
  have he : (2*C) * (∫⁻ ω, f ω ^ γ ∂P) ≤ allowance (2*C) γ + ∫⁻ ω, f ω ∂P := by
    rw [← lintegral_const_mul' _ _ hne]
    refine (lintegral_mono fun ω => sublinear (2*C) (f ω) hγ hg).trans ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  apply ENNReal.le_of_add_le_add_left hf
  rw [← two_mul]
  refine (mul_le_mul_right h 2).trans ?_
  rw [mul_add,← mul_assoc,add_comm (∫⁻ ω, f ω ∂P),add_assoc]
  exact add_le_add_right he _

end Unified.Local16.Single
