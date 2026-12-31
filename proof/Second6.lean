import Space6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

variable {h : ℝ} {ρ : ℝ → ℝ}
theorem space2 (hh : 0 < h) [IsFiniteMeasure (ac ρ)] (x : ℝ) :
    HasDerivAt (deriv (fun w => P.q1 ρ w h)) (P.lap1 ρ x h) x := by
  have hc := P.cp
  have hf : ∀ w, Measurable (P.weight h w) := P.aw h
  have ht : ∀ w, Measurable (P.coordT h w) := P.tw h
  have e : deriv (fun w => P.q1 ρ w h) =
      fun w => ∫ y, P.weight h w y * ((y-w)/h) ∂ac ρ := by
    funext w
    rw [(P.space1 hh w).deriv,rawM,← integral_div]
    apply integral_congr_ae
    filter_upwards with y
    rw [id,mul_div_assoc,P.slope_eq hh]
  rw [e]
  have g : P.lap1 ρ x h =
      ∫ y, P.weight h x y * (P.coordT h x y^2/P.c-1)/h ∂ac ρ := by
    unfold lap1 rawM tm q1
    rw [← integral_div,← integral_sub ((P.square_int hh (ac ρ) x).div_const P.c)
      (P.weight_int hh (ac ρ) x),← integral_div]
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [g]
  apply under (ac ρ) (s := univ) univ_mem (fun w y => P.weight h w y*((y-w)/h))
    (fun w y => P.weight h w y * (P.coordT h w y^2/P.c-1)/h) (by intro w;fun_prop) (by fun_prop)
    (P.cap h*(1+2*P.c)/√(P.c*h)) ((P.cap h*(2*P.c)/P.c+P.cap h)/h)
  · intro y
    rw [← P.slope_eq hh,← mul_div_assoc,abs_div,abs_mul,abs_of_pos (P.wp hh x y),abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (P.weighted_abs hh x y) (sqrt_nonneg _)
  · intro y w _
    rw [abs_div,abs_of_pos hh,mul_sub,mul_one,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hh.le
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (P.wp hh w y).le (sq_nonneg _)) hc.le),
      abs_of_pos (P.wp hh w y)]
    exact add_le_add (div_le_div_of_nonneg_right (P.weighted_sq hh w y) hc.le) (P.bounded_weight hh w y)
  exact fun y w _ => P.w_space2 hh w y
#print axioms space2
end Gen.Par
