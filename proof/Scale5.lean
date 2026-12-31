import Density5
import Insert5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
def coordT (h x y : ℝ) := √(P.c/h)*(y-x)
def weight (h x y : ℝ) := h^(-(P.k+1/2))*φ*exp (-(x-y)^2/(2*h))
def ζ (n : ℝ → ℝ) (t : ℝ) := g t^(1-P.β)*(n t/φ)^P.β
theorem weight_eq {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    P.weight h x y = h^(-(P.k+1/2))*φ*g (P.coordT h x y)^(1/P.c) := by
  have hc := P.cp
  rw [weight,g,← Real.exp_mul,coordT,mul_pow,Real.sq_sqrt (by positivity)]
  congr 2
  field_simp
  ring

theorem scaled {h x : ℝ} (hh : 0 < h) (hz : 0 < z) (n ρ J U : ℝ → ℝ)
    (hn : ∀ t, 0 ≤ n t) (hr : ∀ y, 0 ≤ ρ y)
    (he : ∀ y, P.weight h x y*ρ y/z = n (P.coordT h x y)*√(P.c/h))
    (hj : ∀ y, J y = z*(P.weight h x y/z)^P.α*U (P.coordT h x y)) :
    h*(∫ y, ρ y^P.j * J y) = P.scale z * (∫ t, n t * P.ζ n t * U t) := by
  have hc := P.cp
  let W := fun t => n t * P.ζ n t * U t
  have hp : 0 < √(P.c/h) := by positivity
  have e : (∫ y, W (P.coordT h x y)) = (√(P.c/h))⁻¹ * ∫ t, W t := by
    rw [show (fun y => W (P.coordT h x y)) = fun y => (fun u => W (√(P.c/h)*u)) (y-x) from rfl,
      integral_sub_right_eq_self (fun u => W (√(P.c/h)*u)) x,
      Measure.integral_comp_mul_left W,smul_eq_mul,abs_of_pos (inv_pos.mpr hp)]
  rw [← integral_const_mul]
  calc
    _ = ∫ y, (P.scale z * √(P.c/h))*W (P.coordT h x y) := by
      apply integral_congr_ae
      filter_upwards with y
      have hD := P.density hh (exp_pos _ : 0 < g (P.coordT h x y)) (hn _) (hr y) hz
        (P.weight_eq hh x y) (he y)
      rw [hj]
      unfold scale W ζ g
      linear_combination U (P.coordT h x y)*hD
    _ = _ := by rw [integral_const_mul,e]; unfold W;field_simp
#print axioms scaled
end Gen.Par
