import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Real
namespace Unified.Theory02

def weight (n : ℕ) (x : ℝ) := x^n * exp (-(x^2))
def moment (n : ℕ) := ∫ x : ℝ, weight n x

theorem weight_integrable (n : ℕ) : Integrable (weight n) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by
    exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg n)
  change Integrable (fun x : ℝ => x^n * exp (-(x^2)))
  simpa [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq one_pos hn

theorem weight_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (weight (n+1)) (((n:ℝ)+1)*weight n x - 2*weight (n+2) x) x := by
  have h := ((hasDerivAt_id' x).pow (n+1)).mul (((hasDerivAt_id' x).pow 2).neg.exp)
  unfold weight
  convert h using 1
  norm_num [pow_succ]
  ring

theorem recurrence (n : ℕ) :
    moment (n+2) = ((n:ℝ)+1) * moment n / 2 := by
  have h₁ := (weight_integrable n).const_mul ((n:ℝ)+1)
  have h₂ := (weight_integrable (n+2)).const_mul 2
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (weight_deriv n) (h₁.sub h₂) (weight_integrable (n+1))
  change (∫ x : ℝ, ((n:ℝ)+1)*weight n x - 2*weight (n+2) x) = 0 at h
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul] at h
  unfold moment
  linarith

theorem fourMoments :
    moment 0 = √π ∧ moment 2 = √π/2 ∧ moment 4 = 3*√π/4 ∧ moment 6 = 15*√π/8 := by
  have h : moment 0 = √π := by simpa [moment, weight] using integral_gaussian 1
  have a := recurrence 0
  have b := recurrence 2
  have c := recurrence 4
  norm_num at a b c
  exact ⟨h, by linarith, by linarith, by linarith⟩

#print axioms fourMoments
end Unified.Theory02
