import Law6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h x : ℝ} {ρ : ℝ → ℝ}
theorem change (hh : 0 < h) (x : ℝ) (u : ℝ → ℝ) :
    (∫ y, u (P.coordT h x y)) = (√(P.c/h))⁻¹ * ∫ t, u t := by
  have hc := P.cp
  rw [show (fun y => u (P.coordT h x y)) = fun y => (fun r => u (√(P.c/h)*r)) (y-x) from rfl,
    integral_sub_right_eq_self (fun r => u (√(P.c/h)*r)) x,
    Measure.integral_comp_mul_left u,smul_eq_mul,abs_of_pos (by positivity)]
theorem diag (hh : 0 < h) (hz : 0 < z) (x : ℝ) (ρ : ℝ → ℝ) :
    (∫ y, (P.weight h x y * ρ y)^2) / √(P.c/h) =
      z^2 * ∫ t, P.dens h x z ρ t ^ 2 := by
  have hc := P.cp
  have e : (fun y => (P.weight h x y * ρ y)^2) =
      fun y => (z*√(P.c/h))^2 * (P.dens h x z ρ (P.coordT h x y))^2 := by
    funext y
    rw [← mul_pow]
    congr 1
    linear_combination (norm := (field_simp;ring)) z * P.dens_eq hh x z ρ y
  rw [e,integral_const_mul,P.change hh x (fun t => P.dens h x z ρ t ^ 2)]
  field_simp
theorem dens_m (h x z : ℝ) (hr : Measurable ρ) : Measurable (P.dens h x z ρ) := by
  have hw := P.aw h x
  unfold dens invT
  fun_prop
theorem dens_p (hh : 0 < h) (hz : 0 < z) (hr : ∀ y, 0 ≤ ρ y) (x t : ℝ) :
    0 ≤ P.dens h x z ρ t := by
  unfold dens
  exact div_nonneg (div_nonneg (mul_nonneg (P.wp hh _ _).le (hr _)) hz.le) (sqrt_nonneg _)
theorem law_int (hh : 0 < h) (hz : 0 < z) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (he : (∫ y, P.weight h x y ∂ac ρ) = z) (hb : Measurable b) :
    (∫ t, b t ∂normalized (P.weight h x) (P.coordT h x) (ac ρ)) =
      (∫ t, b t ∂ac (P.dens h x z ρ)) := by
  have hc := P.cp
  apply mul_left_cancel₀ hz.ne'
  rw [← moment (P.aw h x) (P.tw h x) (fun y => (P.wp hh x y).le) hz he hb,
    ac_int hr hp,ac_int (P.dens_m h x z hr) (P.dens_p hh hz hp x)]
  have e : (fun y => ρ y * (P.weight h x y*b (P.coordT h x y))) =
      fun y => (z*√(P.c/h)) * (P.dens h x z ρ (P.coordT h x y)*b (P.coordT h x y)) := by
    funext y
    linear_combination (norm := (field_simp;ring)) z * b (P.coordT h x y) * P.dens_eq hh x z ρ y
  rw [e,integral_const_mul,P.change hh x (fun t => P.dens h x z ρ t * b t)]
  field_simp
#print axioms law_int
#print axioms diag
end Gen.Par
