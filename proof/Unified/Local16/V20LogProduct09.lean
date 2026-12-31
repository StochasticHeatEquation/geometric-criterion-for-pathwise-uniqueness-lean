import Unified.Local16.L04DyadicPrefixes09
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace SHEUnified.Group09L04
open Finset

/-- The subadditivity of the power saves the zero-input case. -/
theorem log_add_one_cost {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) (he' : e ≤ 1) :
    Real.log (1+x) ≤ (1/e) * x^e := by
  have hp := add_pos_of_pos_of_nonneg one_pos hx
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp e)
  rw [Real.log_rpow hp] at h
  have hs := Real.rpow_add_le_add_rpow (show (0:ℝ) ≤ 1 from zero_le_one) hx he.le he'
  rw [Real.one_rpow] at hs
  rw [one_div,inv_mul_eq_div,le_div_iff₀ he]
  linarith only [h,hs]

theorem dyadic_cost {f A K e t : ℝ} (hf : 0 ≤ f) (ha : 0 ≤ A)
    (he : 0 < e) (he' : e ≤ 1) (hk : 2*K*e ≤ 1) :
    Real.log (1 + (2:ℝ)^t * f * (1 + A)^K) ≤
      (1/e) * ((2:ℝ)^(t*e) * (1 + f^(2*e) + A)) := by
  have ha' := add_nonneg zero_le_one ha
  have ht : 0 ≤ (2:ℝ)^t := by positivity
  have h := log_add_one_cost (mul_nonneg (mul_nonneg ht hf)
    (Real.rpow_nonneg ha' K)) he he'
  rw [Real.mul_rpow (mul_nonneg ht hf) (Real.rpow_nonneg ha' K),
    Real.mul_rpow ht hf, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul ha',mul_assoc ((2:ℝ)^(t*e))] at h
  refine h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
  have hf2 : (f^e)^2 = f^(2*e) := by
    rw [mul_comm (2:ℝ),Real.rpow_mul hf,Real.rpow_two]
  have ha2 : ((1+A)^(K*e))^2 ≤ 1+A := by
    rw [← Real.rpow_two,← Real.rpow_mul ha']
    exact Real.rpow_le_self_of_one_le (le_add_of_nonneg_right ha) (by linarith only [hk])
  nlinarith only [sq_nonneg (f^e - (1+A)^(K*e)),sq_nonneg (f^e),hf2,ha2,ha]

/-- i and J are the paper's indices. The right endpoint is included. -/
theorem dyadic_log_product {i J : ℕ} (_hi : 1 ≤ i) (hij : i ≤ J)
    {c K C₀ e : ℝ} (_hc : 0 < c) (_hK : 0 < K) (_hC : 0 ≤ C₀)
    (he : 0 < e) (heu : e < 1) (hk : 2*K*e ≤ 1)
    (b f A : ℕ → ℝ) (hb : ∀ l, i ≤ l → l ≤ J → 0 ≤ b l)
    (hJ : b J ≤ C₀)
    (hf : ∀ l, i < l → l ≤ J → 0 ≤ f l)
    (ha : ∀ l, i < l → l ≤ J → 0 ≤ A l)
    (step : ∀ l, i < l → l ≤ J → b (l-1) - b l ≤
      (1+b l) * (2:ℝ)^(-c * ((l:ℝ)-i)) * f l * (1 + A l)^K) :
    Real.log (1+b i) ≤ Real.log (1+C₀) +
      (1/e) * ∑ l ∈ Ioc i J, (2:ℝ)^(-c*e*((l:ℝ)-i)) * (1 + (f l)^(2*e) + A l) := by
  let w := fun l : ℕ => (2:ℝ)^(-c*e*((l:ℝ)-i)) * (1 + (f l)^(2*e) + A l)
  have localBound (l : ℕ) (hl : i < l) (hu : l ≤ J) :
      Real.log (1+b (l-1)) ≤ Real.log (1+b l) + (1/e)*w l := by
    have p := add_pos_of_pos_of_nonneg one_pos (hb l hl.le hu)
    have p' := add_pos_of_pos_of_nonneg one_pos (hb (l-1) (by omega) (by omega))
    let t := -c * ((l:ℝ)-i)
    let x := (2:ℝ)^t * f l * (1+A l)^K
    have hx : 0 ≤ x := by
      have hf' := hf l hl hu
      have ha' := ha l hl hu
      unfold x
      positivity
    have hs : 1 + b (l-1) ≤ (1 + b l) * (1+x) := by
      unfold x t
      linarith only [step l hl hu]
    have h := Real.log_le_log p' hs
    rw [Real.log_mul p.ne' (add_pos_of_pos_of_nonneg one_pos hx).ne'] at h
    have cost := dyadic_cost (t := t) (hf l hl hu) (ha l hl hu) he heu.le hk
    rw [show t*e = -c*e*((l:ℝ)-i) by unfold t; ring] at cost
    exact h.trans (add_le_add le_rfl cost)
  have tel (j : ℕ) (hij' : i ≤ j) (hj : j ≤ J) :
      Real.log (1+b i) ≤ Real.log (1+b j) + (1/e) * ∑ l ∈ Ioc i j, w l := by
    induction j, hij' using Nat.le_induction with
    | base => simp
    | succ j h ih =>
      have s := localBound (j+1) (by omega) hj
      rw [Nat.add_sub_cancel] at s
      rw [sum_Ioc_succ_top h]
      linarith only [s,ih (by omega)]
  exact (tel J hij le_rfl).trans (add_le_add
    (Real.log_le_log (by have := hb J hij le_rfl; positivity) (add_le_add le_rfl hJ)) le_rfl)

end SHEUnified.Group09L04

#check SHEUnified.Group09L04.log_add_one_cost
#print axioms SHEUnified.Group09L04.log_add_one_cost
#check SHEUnified.Group09L04.dyadic_cost
#print axioms SHEUnified.Group09L04.dyadic_cost
#check SHEUnified.Group09L04.dyadic_log_product
#print axioms SHEUnified.Group09L04.dyadic_log_product
