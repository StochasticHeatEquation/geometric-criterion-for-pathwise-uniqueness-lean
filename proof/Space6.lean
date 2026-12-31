import Dom6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

variable {h : ℝ} {ρ : ℝ → ℝ}
theorem slope_eq (hh : 0 < h) (x y : ℝ) :
    P.coordT h x y / √(P.c*h) = (y-x)/h := by
  have hc := P.cp
  rw [coordT,Real.sqrt_div hc.le,Real.sqrt_mul hc.le]
  field_simp
  rw [Real.sq_sqrt hh.le,mul_comm]
theorem space1 (hh : 0 < h) [IsFiniteMeasure (ac ρ)] (x : ℝ) :
    HasDerivAt (fun w => P.q1 ρ w h) (P.rawM ρ x h id/√(P.c*h)) x := by
  have hc := P.cp
  have hf : ∀ w, Measurable (P.weight h w) := P.aw h
  have ht : ∀ w, Measurable (P.coordT h w) := P.tw h
  unfold rawM
  rw [← integral_div]
  apply under (ac ρ) (s := univ) univ_mem (fun w => P.weight h w)
    (fun w y => P.weight h w y*P.coordT h w y/√(P.c*h)) hf (by fun_prop)
    (P.cap h) (P.cap h*(1+2*P.c)/√(P.c*h))
  · intro y
    rw [abs_of_pos (P.wp hh x y)];exact P.bounded_weight hh x y
  · intro y w _
    rw [abs_div,abs_mul,abs_of_pos (P.wp hh w y),abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (P.weighted_abs hh w y) (sqrt_nonneg _)
  · intro y w _
    rw [mul_div_assoc,P.slope_eq hh]
    exact P.w_space hh w y

theorem square_int (hh : 0 < h) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (fun y => P.weight h x y * P.coordT h x y^2) μ := by
  have hw := P.aw h x
  have ht := P.tw h x
  refine (integrable_const (P.cap h*(2*P.c))).mono' (by fun_prop) (Eventually.of_forall ?_)
  intro y
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (P.wp hh x y).le (sq_nonneg _))]
  exact P.weighted_sq hh x y
theorem weight_int (hh : 0 < h) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (P.weight h x) μ := by
  refine (integrable_const (P.cap h)).mono' (P.aw h x).aestronglyMeasurable (Eventually.of_forall ?_)
  intro y
  rw [Real.norm_eq_abs,abs_of_pos (P.wp hh x y)]
  exact P.bounded_weight hh x y
#print axioms space1
end Gen.Par
