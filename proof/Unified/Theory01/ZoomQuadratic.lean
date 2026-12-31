import Unified.Theory01.ZoomRatio

open MeasureTheory Set Filter Topology SheTheorem Unified.Gaussian
open scoped ContDiff
noncomputable section
namespace Unified.Theory01

namespace ZoomPhysical

/-- A positive gap in inverse variances pays for a quadratic factor. -/
theorem quadratic_heat {t w : ℝ} (ht : 0 < t) (hw : t < w) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, (1 + x^2) * heatKernel t x ≤ K * heatKernel w x := by
  have hw' := ht.trans hw
  let a := 1/(2*t) - 1/(2*w)
  have ha : 0 < a := sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  let N := fun s : ℝ => (Real.sqrt (2 * Real.pi * s))⁻¹
  have hn (s : ℝ) (hs : 0 < s) : 0 < N s := by unfold N; positivity
  have nt := hn t ht
  have nw := hn w hw'
  refine ⟨(1 + 1/a) * N t / N w,by positivity,fun x => ?_⟩
  have p : 1 + x^2 ≤ (1 + 1/a) * Real.exp (a*x^2) := by
    have z : 0 ≤ a*x^2 := by positivity
    have k : (1/a) * (a*x^2) = x^2 := by field_simp
    calc
      _ ≤ (1 + 1/a) * (a*x^2 + 1) := by
        rw [add_mul,one_mul,mul_add (1/a),k]
        linarith [show 0 < 1/a by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  refine (mul_le_mul_of_nonneg_right p (heatKernel_nonneg t x)).trans_eq ?_
  simp only [heatKernel,ite_eq_left ht,ite_eq_left hw']
  change (1 + 1/a) * Real.exp (a*x^2) * (N t * Real.exp (-(x^2)/(2*t))) =
    (1 + 1/a) * N t / N w * (N w * Real.exp (-(x^2)/(2*w)))
  have e : Real.exp (a*x^2) * Real.exp (-(x^2)/(2*t)) = Real.exp (-(x^2)/(2*w)) := by
    rw [← Real.exp_add]
    congr 1
    unfold a
    ring
  rw [← e,← mul_assoc (_ / N w),div_mul_cancel₀ _ nw.ne']
  ring

theorem quadratic_coeff {t : ℝ} (ht : 0 < t) (x : ℝ) :
    1 + |-(x / t)| + |x^2 / t^2 - 1/t| ≤ (1 + 2/t + 1/t^2) * (1 + x^2) := by
  have u : |x| ≤ 1 + x^2 := by nlinarith [sq_nonneg (|x|-1), sq_abs x]
  rw [abs_neg,abs_div,abs_of_pos ht]
  refine (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right u ht.le))
    (abs_sub _ _)).trans ?_
  rw [abs_of_nonneg (show 0 ≤ x^2/t^2 by positivity),abs_of_pos (show 0 < 1/t by positivity)]
  have z : 0 ≤ x^2 / t := by positivity
  have w : 0 ≤ 1 / t^2 := by positivity
  apply sub_nonneg.mp
  convert add_nonneg (add_nonneg (sq_nonneg x) z) w using 1
  ring

end ZoomPhysical
end Unified.Theory01
