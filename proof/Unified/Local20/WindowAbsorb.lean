import Unified.Local20.WindowCost

/-! Uniform absorption of a sublinear cost under the probability measure. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window

def allowance (K : ℝ≥0∞) (g : ℝ) :=
  2*K * ((2*K) ^ (1/(1-g):ℝ)) ^ g

theorem allowance_fin {K : ℝ≥0∞} {g : ℝ} (hk : K ≠ ∞) (hg : 0 < g) (hg' : g < 1) :
    allowance K g ≠ ∞ := by
  have hp := sub_pos.mpr hg'
  unfold allowance
  finiteness

theorem small_power (K z : ℝ≥0∞) {g : ℝ} (hg : 0 < g) (hg' : g < 1) :
    2*K * z^g ≤ allowance K g + z := by
  have hp := sub_pos.mpr hg'
  rcases le_total z ((2*K) ^ (1/(1-g):ℝ)) with h|h
  · exact (mul_le_mul_right (ENNReal.rpow_le_rpow h hg.le) _).trans le_self_add
  · have hc := ENNReal.rpow_le_rpow h hp.le
    rw [← ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one] at hc
    refine (mul_le_mul_left hc _).trans ?_
    rw [← ENNReal.rpow_add_of_nonneg _ _ hp.le hg.le,sub_add_cancel,ENNReal.rpow_one]
    exact le_add_self

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem absorption {U : Ω → ℝ≥0∞} {b K : ℝ≥0∞} {g : ℝ}
    (hg : 0 < g) (hg' : g < 1) (hk : K ≠ ∞)
    (hu : (∫⁻ ω, U ω ∂P) ≠ ∞)
    (he : (∫⁻ ω, U ω ∂P) ≤ b + K * ∫⁻ ω, U ω ^ g ∂P) :
    (∫⁻ ω, U ω ∂P) ≤ 2*b + allowance K g := by
  apply ENNReal.le_of_add_le_add_left hu
  rw [← two_mul,add_comm (2*b),← add_assoc,add_comm _ (allowance K g)]
  refine (mul_le_mul_right he 2).trans ?_
  rw [mul_add,← mul_assoc,add_comm (2*b)]
  refine add_le_add_left ?_ _
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) hk)]
  refine (lintegral_mono fun ω => small_power K (U ω) hg hg').trans_eq ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]

end Unified.Local20.Window
#print axioms Unified.Local20.Window.absorption
