import Unified.Theory09.Tensor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology Polynomial
noncomputable section
namespace Unified.Theory09

/-- An elementary factor of the product rule. The cutoff is either the
original bump (inside value 1) or a derivative (inside value 0). -/
structure Window (χ : ℝ → ℝ) (c R K : ℝ) : Prop where
  bound : ∀ x, |χ x| ≤ K
  inner : ∀ x, |x| < R → χ x = c
  outer : ∀ x, 2*R < |x| → χ x = 0

/-- P is any of the approximating polynomial or its first two derivatives.
The tail estimate is only required in whichever coordinate leaves the
inner square. K bounds the cutoffs, the two weights and the target. -/
theorem weighted_error {R K ε δ c d : ℝ} {χ ψ U V P f : ℝ → ℝ}
    (hr : 0 < R) (hk : 1 ≤ K) (he : 0 < ε) (he₁ : ε ≤ 1) (ht : 0 ≤ δ)
    (hc : Window χ c R K) (hd : Window ψ d R K)
    (hu : ∀ x, |U x| ≤ K) (hv : ∀ y, |V y| ≤ K)
    (hu' : ∀ x, R ≤ |x| → |U x| ≤ δ) (hv' : ∀ y, R ≤ |y| → |V y| ≤ δ)
    (hf : ∀ r, |f r| ≤ K)
    (hp : ∀ r ∈ Icc (-(4*R)) (4*R), |P r - f r| ≤ ε)
    (x y : ℝ) :
    |U x * V y * (χ x * ψ y * P (x-y) / (1+ε) - c*d*f (x-y))| ≤
      K^2 * (K^2 * (ε * (1+K))) + δ*K * (K^2*(K+1) + K^2*K) := by
  have hk₀ : 0 ≤ K := zero_le_one.trans hk
  have hc₀ : |c| ≤ K := hc.inner 0 (by simpa using hr) ▸ hc.bound 0
  have hd₀ : |d| ≤ K := hd.inner 0 (by simpa using hr) ▸ hd.bound 0
  have hcd : |c*d| ≤ K^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul hc₀ hd₀ (abs_nonneg _) hk₀
  have hbox (hx : |x| ≤ 2*R) (hy : |y| ≤ 2*R) :
      |P (x-y) - f (x-y)| ≤ ε :=
    hp _ (abs_le.mp ((abs_sub _ _).trans (by linarith)))
  have hdiv (z : ℝ) : |z / (1+ε)| ≤ |z| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1+ε)]
    exact div_le_self (abs_nonneg _) (by linarith)
  rw [abs_mul]
  by_cases h : |x| < R ∧ |y| < R
  · rw [hc.inner x h.1,hd.inner y h.2]
    have huV : |U x * V y| ≤ K^2 := by
      rw [abs_mul,sq]
      exact mul_le_mul (hu x) (hv y) (abs_nonneg _) hk₀
    refine le_add_of_le_of_nonneg (mul_le_mul huV ?_ (abs_nonneg _) (sq_nonneg _)) (by positivity)
    have ha := hbox (by linarith [h.1]) (by linarith [h.2])
    rw [show c*d*P (x-y)/(1+ε)-c*d*f (x-y) =
      c*d*((P (x-y)-f (x-y)-ε*f (x-y))/(1+ε)) by field_simp; ring,abs_mul]
    refine mul_le_mul hcd ((hdiv _).trans ((abs_sub _ _).trans ?_)) (abs_nonneg _) (sq_nonneg _)
    rw [abs_mul, abs_of_pos he]
    linarith [mul_le_mul_of_nonneg_left (hf (x-y)) he.le]
  have huV : |U x * V y| ≤ δ*K := by
    rw [abs_mul]
    by_cases hx : |x| < R
    · rw [mul_comm δ]
      exact mul_le_mul (hu x) (hv' y (le_of_not_gt fun hy => h ⟨hx,hy⟩)) (abs_nonneg _) hk₀
    exact mul_le_mul (hu' x (le_of_not_gt hx)) (hv y) (abs_nonneg _) ht
  refine le_add_of_nonneg_of_le (by positivity)
    (mul_le_mul huV ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) (by positivity))
  · refine (hdiv _).trans ?_
    by_cases hx : |x| ≤ 2*R
    · by_cases hy : |y| ≤ 2*R
      · rw [abs_mul,abs_mul,sq]
        refine mul_le_mul (mul_le_mul (hc.bound x) (hd.bound y) (abs_nonneg _) hk₀)
          ?_ (abs_nonneg _) (by positivity)
        linarith [abs_sub_abs_le_abs_sub (P (x-y)) (f (x-y)),hbox hx hy,hf (x-y)]
      · rw [hd.outer y (lt_of_not_ge hy),mul_zero,zero_mul,abs_zero]
        positivity
    · rw [hc.outer x (lt_of_not_ge hx),zero_mul,zero_mul,abs_zero]
      positivity
  · rw [abs_mul]
    exact mul_le_mul hcd (hf _) (abs_nonneg _) (sq_nonneg _)

#print axioms weighted_error
end Unified.Theory09
