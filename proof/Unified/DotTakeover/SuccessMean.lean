import Mathlib
open MeasureTheory Filter
namespace Group01
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem success_mean (m : ℕ → MeasurableSpace Ω) (W : ℕ → Ω → ℝ)
    (b r : ℝ) (hb : 0 < b) (N : ℕ) (A : Set Ω) (hA : MeasurableSet A)
    (init : W 0 = A.indicator (fun _ => (1:ℝ)))
    (fil : ∀ j < N, m j ≤ m₀)
    (step : ∀ j < N, μ[W (j+1) | m j] =ᵐ[μ] (b^r) • W j) :
    (∫ ω, W N ω ∂μ) = μ.real A * (b^N)^r := by
  have h : (∫ ω, W N ω ∂μ) = μ.real A * (b^r)^N := by
    induction N with
    | zero =>
      rw [init, pow_zero, mul_one]
      exact integral_indicator_one hA
    | succ n ih =>
      have hn := ih (fun j hj => fil j (by omega)) (fun j hj => step j (by omega))
      rw [← integral_condExp (μ := μ) (f := W (n+1)) (fil n (by omega)),
        integral_congr_ae (step n (by omega))]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hn, pow_succ]
      ring
  rw [h, ← Real.rpow_mul_natCast hb.le, mul_comm r, Real.rpow_natCast_mul hb.le]

theorem success_time (b r T s : ℝ) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (i n : ℕ) (window : (i = 0 ∧ s ≤ T) ∨ (0 < i ∧ s ≤ b^(i-1))) :
    (b^r)^n ≤ max (max 1 (b^(-r))) (T^r) * (b^(i+n))^r * s^(-r) := by
  let C := max (max 1 (b^(-r))) (T^r)
  have cmp : s^r ≤ C * (b^i)^r := by
    rcases window with ⟨rfl,h⟩ | ⟨hi,h⟩
    · simp only [pow_zero, Real.one_rpow, mul_one]
      exact (Real.rpow_le_rpow hs.le h hr.le).trans (le_max_right _ _)
    · have eq : (b^(i-1))^r = b^(-r) * (b^i)^r := by
        rw [Real.rpow_neg hb.le, show b^i = b * b^(i-1) by
          rw [← pow_succ', Nat.sub_add_cancel hi], Real.mul_rpow hb.le (by positivity)]
        exact (inv_mul_cancel_left₀ (by positivity : b^r ≠ 0) _).symm
      exact (Real.rpow_le_rpow hs.le h hr.le).trans
        (eq.le.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)))
  rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < s^r),
    pow_add, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hb.le n r, mul_comm (n:ℝ), Real.rpow_mul_natCast hb.le]
  exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right cmp (by positivity)).trans_eq
    (mul_assoc _ _ _))

#print axioms success_mean
#print axioms success_time
end Group01
