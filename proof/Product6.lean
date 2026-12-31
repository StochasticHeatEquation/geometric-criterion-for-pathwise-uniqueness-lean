import Single6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h : ℝ} {ρ : ℝ → ℝ}
def prodK (x h : ℝ) (k : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  P.weight h x p.1 * P.weight h x p.2 * k (P.coordT h x p.1) (P.coordT h x p.2)
theorem prod_meas (x h : ℝ) {k : ℝ → ℝ → ℝ} (hk : Measurable (Function.uncurry k)) :
    Measurable (P.prodK x h k) :=
  ((P.aw h x).comp measurable_fst |>.mul ((P.aw h x).comp measurable_snd)).mul
    (hk.comp (((P.tw h x).comp measurable_fst).prodMk ((P.tw h x).comp measurable_snd)))
theorem width_le (t s : ℝ) : |width t s| ≤ 1 := by
  unfold width Unified.Theory08.K
  rw [abs_of_nonneg (by positivity),neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [Real.add_one_le_exp (119/100*|t-s|)]
theorem prod_bound (hh : 0 < h) (x : ℝ) (p : ℝ × ℝ) {k : ℝ → ℝ → ℝ}
    (hk : ∀ t s, |k t s| ≤ 1) : |P.prodK x h k p| ≤ P.cap h ^ 2 := by
  rw [prodK,abs_mul,abs_of_pos (mul_pos (P.wp hh x p.1) (P.wp hh x p.2)),sq]
  exact (mul_le_of_le_one_right (mul_pos (P.wp hh x _) (P.wp hh x _)).le (hk _ _)).trans
    (mul_le_mul (P.bounded_weight hh x _) (P.bounded_weight hh x _)
      (P.wp hh x _).le (P.cap_p hh).le)
theorem prod_m_bound (hh : 0 < h) (x : ℝ) (p : ℝ × ℝ) :
    |P.prodK x h pairM p| ≤ P.cap h ^ 2*(4*P.c) := by
  have a := P.wp hh x p.1
  have b := P.wp hh x p.2
  have c := P.cap_p hh
  have d := P.cp
  rw [prodK,pairM,← mul_assoc,abs_mul,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (by positivity)
    (show |Unified.Theory08.K _ _| ≤ 1 by rw [← Real.norm_eq_abs];exact K_bound _ _)).trans ?_
  have e := mul_le_mul (P.weighted_sq hh x p.1) (show P.weight h x p.2 ≤ P.cap h from
    P.bounded_weight hh x p.2) b.le (by positivity)
  have f := mul_le_mul (P.weighted_sq hh x p.2) (show P.weight h x p.1 ≤ P.cap h from
    P.bounded_weight hh x p.1) a.le (by positivity)
  linarith
theorem prod_eq (x h : ℝ) (k : ℝ → ℝ → ℝ) [IsFiniteMeasure (ac ρ)]
    (hi : Integrable (P.prodK x h k) ((ac ρ).prod (ac ρ))) :
    (∫ p, P.prodK x h k p ∂(ac ρ).prod (ac ρ)) = P.two ρ x h k := by
  rw [integral_prod _ hi]
  unfold two prodK
  simp only [mul_assoc,integral_const_mul]
#print axioms prod_m_bound
#print axioms prod_eq
end Gen.Par
