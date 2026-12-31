import Unified.Compensator
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Nonnegative Laplace representation for the entropy test, including
the absorbing endpoint x = 0. The linear part is kept inside the remainder. -/
open MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace Unified.Local16

def entropy (x : ℝ) := x * log x - x + 1

def remainderTest (x c : ℝ) := exp (-(c*x)) - exp (-c) + c*(x-1)*exp (-c)

theorem remainderTest_nonneg (x c : ℝ) : 0 ≤ remainderTest x c := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(c*x)+c)) (exp_pos (-c)).le
  rw [← Real.exp_add,add_neg_cancel_right] at h
  unfold remainderTest
  linarith

theorem oriented_integral (x : ℝ) (f : ℝ → ℝ) :
    (∫ u in Ioo (min x 1) (max x 1), |x-u| * f u) =
      ∫ u in (1:ℝ)..x, (x-u)*f u := by
  rw [← integral_Ioc_eq_integral_Ioo]
  rcases le_total 1 x with h|h
  · rw [min_eq_right h,max_eq_left h,intervalIntegral.integral_of_le h]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by
      rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
  · rw [min_eq_left h,max_eq_right h,intervalIntegral.integral_of_ge h,← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by
      rw [abs_of_nonpos (sub_nonpos.mpr hu.1.le),neg_mul]

theorem exponential_remainder (x : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ u in (1:ℝ)..x, (x-u)*exp (-(c*u))) = remainderTest x c / c^2 := by
  let G := fun u => (1-(x-u)*c)*exp (-(c*u)) / c^2
  have hd (u : ℝ) (_ : u ∈ uIcc 1 x) : HasDerivAt G ((x-u)*exp (-(c*u))) u := by
    have h := hasDerivAt_id' u
    convert (((((h.const_sub x).mul_const c).const_sub 1).mul
      ((h.const_mul c).neg.exp)).div_const (c^2)) using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hi : Continuous (fun u => (x-u)*exp (-(c*u))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  simp only [G,remainderTest,sub_self,zero_mul,sub_zero,mul_one,one_mul]
  ring

theorem inv_remainder {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in (1:ℝ)..x, (x-u)*u⁻¹) = entropy x := by
  have he : (∫ u in (1:ℝ)..x, (x-u)*u⁻¹) = ∫ u in (1:ℝ)..x, x*u⁻¹ - 1 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ 0 by simp [ae_iff]] with u hu _
    rw [sub_mul,mul_inv_cancel₀ hu]
  rw [he]
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [entropy]
  have hi : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 x :=
    by
      have hn : ∀ u ∈ uIcc (1:ℝ) x, id u ≠ 0 :=
        fun _ hu => ((lt_min zero_lt_one h).trans_le hu.1).ne'
      exact (continuousOn_id.inv₀ hn).intervalIntegrable
  rw [intervalIntegral.integral_sub (hi.const_mul x) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one h,
    intervalIntegral.integral_const,div_one,smul_eq_mul,entropy]
  ring

end Unified.Local16
