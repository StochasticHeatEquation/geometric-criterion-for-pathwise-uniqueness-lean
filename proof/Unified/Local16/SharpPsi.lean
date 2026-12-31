import Unified.Local16.FractionRate
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Sharp global quadratic bounds for the exponential remainder. -/
open MeasureTheory Set Filter Real Unified.Stable Unified.Stable.Laplace
open scoped ENNReal
noncomputable section
namespace Unified.Local16

theorem psi_primitive (x : ℝ) :
    psi x = ∫ u in (0:ℝ)..1, x^2 * (1-u) * exp (-(x*u)) := by
  let G := fun u : ℝ => (1-x*(1-u))*exp (-(x*u))
  have hd (u : ℝ) (_ : u ∈ uIcc 0 1) :
      HasDerivAt G (x^2 * (1-u) * exp (-(x*u))) u := by
    have h := hasDerivAt_id' u
    convert ((((h.const_sub 1).const_mul x).const_sub 1).mul
      ((h.const_mul x).neg.exp)) using 1
    simp only [Pi.neg_apply]
    ring
  have hi : Continuous (fun u : ℝ => x^2 * (1-u) * exp (-(x*u))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  simp only [G,psi,sub_self,mul_zero,sub_zero,neg_zero,exp_zero,mul_one,one_mul]
  ring

theorem psi_kernel (x c : ℝ) :
    (∫ u in (0:ℝ)..1, x^2 * (1-u) * c) = x^2/2 * c := by
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (g := fun u : ℝ => u) (intervalIntegrable_const)
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
  simp only [smul_eq_mul]
  ring

theorem psi_half_upper {x : ℝ} (hx : 0 ≤ x) : psi x ≤ x^2 / 2 := by
  have h : Continuous (fun u : ℝ => x^2 * (1-u) * exp (-(x*u))) := by fun_prop
  have h' : Continuous (fun u : ℝ => x^2 * (1-u) * 1) := by fun_prop
  rw [psi_primitive,← mul_one (x^2/2),← psi_kernel]
  refine intervalIntegral.integral_mono_on zero_le_one (h.intervalIntegrable _ _)
    (h'.intervalIntegrable _ _) (fun u hu => ?_)
  exact mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx hu.1)))
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.2))

theorem psi_half_lower (x : ℝ) : x^2 / 2 * exp (-|x|) ≤ psi x := by
  have h : Continuous (fun u : ℝ => x^2 * (1-u) * exp (-(x*u))) := by fun_prop
  have h' : Continuous (fun u : ℝ => x^2 * (1-u) * exp (-|x|)) := by fun_prop
  rw [psi_primitive,← psi_kernel]
  refine intervalIntegral.integral_mono_on zero_le_one (h'.intervalIntegrable _ _)
    (h.intervalIntegrable _ _) (fun u hu => ?_)
  have hx : x*u ≤ |x| := (mul_le_mul_of_nonneg_right (le_abs_self x) hu.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) hu.2)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hx))
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.2))

def fracLoss (q z : ℝ) := 1 + q*z - (1+z)^q

theorem fracLoss_nonneg {q z : ℝ} (hq : 0 < q) (hq' : q < 1) (hz : 0 < z) :
    0 ≤ fracLoss q z :=
  sub_nonneg.mpr (rpow_one_add_le_one_add_mul_self (by linarith) hq.le hq'.le)

theorem loss_identity {z : ℝ} (hz : 0 < z) (q : ℝ) :
    (1-q)*logDrift z - fracLoss q z =
      (1+z)*psi ((1-q)*log (1+z)) := by
  have h : 0 < 1+z := by positivity
  have he : (1+z)^q = (1+z)*exp (-((1-q)*log (1+z))) := by
    rw [Real.rpow_def_of_pos h,show log (1+z)*q = log (1+z) + -((1-q)*log (1+z)) by ring,
      exp_add,exp_log h]
  unfold logDrift fracLoss psi
  rw [he]
  ring

end Unified.Local16
