import Unified.Local20.WindowL1

/-! A normalized form of the interpolation in regularized-stopped-moments.
Splitting the integrand at R = 1 + ‖f‖₁ + ‖f‖₂ includes the endpoint j=1. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window

theorem split_power {j : ℝ} (hj : 1 ≤ j) (hj' : j < 2) {R : ℝ≥0∞} (hR : R ≠ 0)
    (z : ℝ≥0∞) (hz : z ≠ ∞) :
    z^j ≤ R^(j-1)*z + R^(j-2)*z^(2:ℝ) := by
  rcases le_total z R with h|h
  · apply le_trans _ le_self_add
    have he := ENNReal.rpow_add_of_nonneg (x := z) (j-1) 1
      (sub_nonneg.mpr hj) zero_le_one
    rw [sub_add_cancel,ENNReal.rpow_one] at he
    rw [he]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow h (sub_nonneg.mpr hj)) _
  · apply le_trans _ le_add_self
    have he := ENNReal.rpow_add (j-2) 2 (ne_of_gt ((pos_iff_ne_zero.mpr hR).trans_le h)) hz
    rw [sub_add_cancel] at he
    rw [he]
    apply mul_le_mul_left
    rw [← neg_sub,ENNReal.rpow_neg,ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h (sub_nonneg.mpr hj'.le))

theorem power_bound {j : ℝ} (hj : 1 ≤ j) (hj' : j < 2) {R : ℝ≥0∞} (hR : R ≠ 0)
    (hf : R ≠ ∞) {f : Field} (hm : Measurable f) (m : Measure Plane)
    (h1 : (∫⁻ p, ‖f p‖ₑ ∂m) ≤ R) (h2 : eLpNorm' f 2 m ≤ R) :
    (∫⁻ p, ‖f p‖ₑ ^ j ∂m) ≤ 2 * R ^ j := by
  have hq := ENNReal.rpow_le_rpow h2 (by norm_num : (0:ℝ) ≤ 2)
  rw [eLpNorm',← ENNReal.rpow_mul,show 1/(2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at hq
  refine le_trans (lintegral_mono fun p => split_power hj hj' hR ‖f p‖ₑ eNorm_ne_top) ?_
  rw [lintegral_add_left (show Measurable (fun p => R^(j-1)*‖f p‖ₑ) from measurable_const.mul hm.eNorm),
    lintegral_const_mul _ hm.eNorm,lintegral_const_mul _ (hm.eNorm.pow_const _)]
  refine (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right hq _)).trans_eq ?_
  have h := ENNReal.rpow_add (j-1) 1 hR hf
  rw [sub_add_cancel,ENNReal.rpow_one] at h
  rw [← h,← ENNReal.rpow_add _ _ hR hf,sub_add_cancel,two_mul]

end Unified.Local20.Window
#print axioms Unified.Local20.Window.power_bound
