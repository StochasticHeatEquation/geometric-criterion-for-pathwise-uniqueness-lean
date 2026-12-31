import Unified.Theory04.Roots
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Polynomial MeasureTheory
namespace Unified.Theory04

def J (p : ℝ[X]) : ℝ := ∫ x in (-1:ℝ)..1, p.eval x

theorem J_add (p q : ℝ[X]) : J (p+q) = J p + J q := by
  simp only [J, eval_add]
  exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
    (q.continuous.intervalIntegrable _ _)

theorem J_sub (p q : ℝ[X]) : J (p-q) = J p - J q := by
  simp only [J, eval_sub]
  exact intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _)
    (q.continuous.intervalIntegrable _ _)

theorem J_scale (a : ℝ) (p : ℝ[X]) : J (C a * p) = a * J p := by
  simp only [J, eval_mul, eval_C, intervalIntegral.integral_const_mul]

theorem J_D (p : ℝ[X]) : J (derivative p) = p.eval 1 - p.eval (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
    (p.derivative.continuous.intervalIntegrable _ _)

theorem ortho_raw {k n : ℕ} (hk : k ≤ n) (q : ℝ[X]) (hq : q.natDegree < k) :
    J (derivative^[k] (base n) * q) = 0 := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
    have he := J_D (derivative^[k] (base n) * q)
    rw [derivative_mul, J_add, eval_mul, eval_mul, vanishes hk (by norm_num),
      vanishes hk (by norm_num)] at he
    have hz : J (derivative^[k] (base n) * derivative q) = 0 := by
      by_cases hq0 : q.natDegree = 0
      · simp [derivative_of_natDegree_zero hq0, J]
      · exact ih (by omega) _ (by have := natDegree_derivative_le q; omega)
    rw [Function.iterate_succ_apply']
    linarith

theorem ortho (n : ℕ) (q : ℝ[X]) (hq : q.natDegree < n) :
    J (rodrigues n * q) = 0 := by
  have h := ortho_raw (le_refl n) q hq
  unfold base at h
  rw [rodrigues, mul_assoc, J_scale, h, mul_zero]

theorem mean (n : ℕ) : J (rodrigues (n+1)) = 0 := by
  simpa using ortho (n+1) 1 (by simp)

theorem three (n : ℕ) :
    C ((n:ℝ)+2)*rodrigues (n+2) =
    C (2*(n:ℝ)+3)*(X*rodrigues (n+1)) - C ((n:ℝ)+1)*rodrigues n := by
  simp only [map_add, map_mul, map_ofNat, map_one, map_natCast]
  have h := raise (n+1)
  rw [Nat.cast_succ] at h
  linear_combination -h - lowering n

def slopeP (n : ℕ) (t : ℝ) := rodrigues n /ₘ (X-C t)
def D (n : ℕ) (t : ℝ) := J (slopeP n t)

theorem slope_id (n : ℕ) (t : ℝ) :
    (X-C t)*slopeP n t = rodrigues n - C ((rodrigues n).eval t) := by
  have h := modByMonic_add_div (rodrigues n) (X-C t)
  rw [modByMonic_X_sub_C_eq_C_eval, add_comm] at h
  exact eq_sub_iff_add_eq.mpr h

theorem slope_rec (n : ℕ) (t : ℝ) :
    C ((n:ℝ)+2)*slopeP (n+2) t =
    C (2*(n:ℝ)+3)*(rodrigues (n+1) + C t * slopeP (n+1) t) -
    C ((n:ℝ)+1)*slopeP n t := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero t)
  have h := congrArg (eval t) (three n)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h
  have hc := congrArg (C : ℝ →+* ℝ[X]) h
  rw [map_mul, map_sub, map_mul, map_mul, map_mul] at hc
  linear_combination C ((n:ℝ)+2) * slope_id (n+2) t -
    C (2*(n:ℝ)+3) * C t * slope_id (n+1) t +
    C ((n:ℝ)+1) * slope_id n t + three n - hc

theorem D_rec (n : ℕ) (t : ℝ) :
    ((n:ℝ)+2)*D (n+2) t =
      (2*(n:ℝ)+3)*(t*D (n+1) t) - ((n:ℝ)+1)*D n t := by
  have h := congrArg J (slope_rec n t)
  simpa only [J_scale, J_sub, J_add, mean, zero_add, D] using h

theorem det (n : ℕ) (t : ℝ) :
    ((n:ℝ)+1) * ((rodrigues n).eval t * D (n+1) t -
      (rodrigues (n+1)).eval t * D n t) = 2 := by
  induction n with
  | zero =>
    have h0 : rodrigues 0 = 1 := by simp [rodrigues]
    have h1 : rodrigues 1 = X := by simpa using rod_next 0
    have hs : slopeP 1 t = 1 := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero t)
      rw [slope_id, h1, eval_X, mul_one]
    have hz : slopeP 0 t = 0 := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero t)
      rw [slope_id, h0, eval_one, map_one, sub_self, mul_zero]
    norm_num [D, hs, hz, h0, J]
  | succ n ih =>
    have h := congrArg (eval t) (three n)
    simp only [eval_mul, eval_sub, eval_X, eval_C] at h
    rw [Nat.cast_succ]
    linear_combination (rodrigues (n+1)).eval t * D_rec n t - D (n+1) t * h + ih

#print axioms ortho
#print axioms det
end Unified.Theory04
