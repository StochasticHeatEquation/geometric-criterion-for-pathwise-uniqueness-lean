import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
open Polynomial
namespace Unified.Theory04

/-- Same convention as Local19.Rodrigues. -/
def rodrigues (n : ℕ) : ℝ[X] :=
  C ((2 ^ n * (n.factorial : ℝ))⁻¹) * derivative^[n] ((X ^ 2 - 1) ^ n)

theorem dx (n : ℕ) (p : ℝ[X]) :
    derivative (derivative^[n] (X*p)) =
      X * derivative (derivative^[n] p) + (n+1 : ℝ[X]) * derivative^[n] p := by
  induction n with
  | zero => simp [derivative_mul, add_comm]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [map_add, derivative_mul, derivative_X, derivative_natCast, derivative_one,
      Nat.cast_succ]
    ring

theorem commute (n : ℕ) (p : ℝ[X]) :
    derivative^[n] ((X^2-1)*derivative p) =
      (X^2-1)*derivative (derivative^[n] p) +
      (n+1 : ℝ[X])*X*derivative^[n] p + ((n : ℝ[X])-1)*derivative^[n] (X*p) := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, Nat.cast_zero]; ring
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, map_add, map_sub, derivative_mul,
      derivative_sq, derivative_X, derivative_natCast, derivative_one, Nat.cast_succ,
      dx, map_ofNat]
    ring

theorem raw (n : ℕ) :
    ((X:ℝ[X])^2-1)*derivative ((X^2-1)^n) =
      C (2*(n:ℝ)) * (X*(X^2-1)^n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, pow_succ (X^2-1 : ℝ[X]) n]
    simp only [Nat.cast_succ, derivative_sq, map_sub, derivative_one, derivative_X,
      map_add, map_one, map_mul, map_ofNat, map_natCast]
    ring

theorem raise_raw (n : ℕ) :
    ((X:ℝ[X])^2-1)*derivative (derivative^[n] ((X^2-1)^n)) =
      (n+1 : ℝ[X]) * (derivative^[n] (X*(X^2-1)^n) - X*derivative^[n] ((X^2-1)^n)) := by
  have h := commute n ((X^2-1)^n)
  rw [raw, iterate_derivative_C_mul, map_mul, map_ofNat, map_natCast] at h
  linear_combination -h

theorem rod_next (n : ℕ) :
    rodrigues (n+1) = C ((2 ^ n * (n.factorial : ℝ))⁻¹) *
      derivative^[n] (X*(X^2-1)^n) := by
  have h : derivative (((X:ℝ[X])^2-1)^(n+1)) =
      C (2*((n:ℝ)+1)) * (X*(X^2-1)^n) := by
    rw [derivative_pow_succ]
    simp only [derivative_sq, map_sub, derivative_one, derivative_X, map_mul, map_ofNat]
    ring
  rw [rodrigues, Function.iterate_succ_apply, h, iterate_derivative_C_mul, ← mul_assoc,
    ← map_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  congr 2
  have hn : (0:ℝ) < n.factorial := by positivity
  field_simp

theorem raise (n : ℕ) :
    (X^2-1)*derivative (rodrigues n) = (n+1 : ℝ[X])*(rodrigues (n+1)-X*rodrigues n) := by
  rw [rod_next, rodrigues, derivative_C_mul]
  linear_combination C ((2 ^ n * (n.factorial : ℝ))⁻¹) * raise_raw n

theorem deriv_next (n : ℕ) :
    derivative (rodrigues (n+1)) = X*derivative (rodrigues n) + (n+1 : ℝ[X])*rodrigues n := by
  rw [rod_next, rodrigues, derivative_C_mul, derivative_C_mul, dx]
  ring

theorem lowering (n : ℕ) :
    (1-X^2)*derivative (rodrigues (n+1)) + (n+1 : ℝ[X])*X*rodrigues (n+1) =
      (n+1 : ℝ[X])*rodrigues n := by
  rw [deriv_next]
  linear_combination -X * raise n

theorem lowering_eval {j : ℕ} (hj : 1 ≤ j) (u : ℝ) :
    (1-u^2)*(derivative (rodrigues j)).eval u + j*u*(rodrigues j).eval u =
      j*(rodrigues (j-1)).eval u := by
  cases j with
  | zero => omega
  | succ n =>
    simpa only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_natCast,
      Nat.succ_sub_one, Nat.cast_succ] using congrArg (eval u) (lowering n)

#print axioms lowering_eval
#print axioms lowering
end Unified.Theory04
