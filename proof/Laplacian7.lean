import Pairing7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h : ℝ} {ρ : ℝ → ℝ}
def gaussY (h x r y : ℝ) := P.cap h * exp (-r*(x-y)^2/(2*h))
theorem gy1 (h x r y : ℝ) :
    HasDerivAt (P.gaussY h x r) (P.gaussY h x r y*(r*(x-y)/h)) y := by
  have d := (((((hasDerivAt_id' y).const_sub x).pow 2).const_mul (-r)).div_const (2*h)).exp
  convert d.const_mul (P.cap h) using 1
  · rfl
  simp only [gaussY,Pi.pow_apply]
  push_cast
  ring
theorem gy2 (hh : 0 < h) (x r y : ℝ) :
    deriv (deriv (P.gaussY h x r)) y =
      (r^2*(P.gaussY h x r y*P.coordT h x y^2)/P.c-r*P.gaussY h x r y)/h := by
  have e : deriv (P.gaussY h x r) = fun y => P.gaussY h x r y*(r*(x-y)/h) :=
    funext (fun t => (P.gy1 h x r t).deriv)
  have d := (P.gy1 h x r y).mul ((((hasDerivAt_id' y).const_sub x).const_mul r).div_const h)
  rw [e,show deriv (fun y => P.gaussY h x r y*(r*(x-y)/h)) y = _ from d.deriv,P.coord_sq hh]
  have hc := P.cp
  field_simp
  ring
theorem singleLap (hh : 0 < h) [IsFiniteMeasure (ac ρ)] (x : ℝ) :
    (∫ y, deriv (deriv (P.weight h x)) y ∂ac ρ) = P.lap1 ρ x h ∧
    (∫ y, deriv (deriv (fun s => P.weight h x s*g (P.coordT h x s))) y ∂ac ρ) =
      P.lap2 ρ x h := by
  have e : P.weight h x = P.gaussY h x 1 := by funext y;simp [weight,gaussY,cap]
  have f : (fun s => P.weight h x s*g (P.coordT h x s)) = P.gaussY h x (1+P.c) := by
    funext y
    rw [weight,g,P.coord_sq hh,gaussY,cap,mul_assoc,← exp_add]
    congr 2
    ring
  have gi (y : ℝ) : ‖g (P.coordT h x y)‖ ≤ 1 := by
    rw [g,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hw := P.aw h x
  have ht := P.tw h x
  have ig : Integrable (fun y => P.weight h x y*g (P.coordT h x y)) (ac ρ) := by
    refine (P.weight_int hh (ac ρ) x).mono (by unfold g;fun_prop) (Eventually.of_forall ?_)
    intro y
    rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (gi y)
  have it : Integrable (fun y => P.weight h x y*tg (P.coordT h x y)) (ac ρ) := by
    refine (P.square_int hh (ac ρ) x).mono (by unfold tg g;fun_prop) (Eventually.of_forall ?_)
    intro y
    rw [tg,← mul_assoc,norm_mul (_ * _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (gi y)
  constructor
  · rw [e]
    simp_rw [P.gy2 hh,← e,one_pow,one_mul]
    rw [integral_div,integral_sub ((P.square_int hh (ac ρ) x).div_const _) (P.weight_int hh (ac ρ) x),
      integral_div];rfl
  rw [f]
  simp_rw [P.gy2 hh,← f]
  have r (y : ℝ) : P.weight h x y * g (P.coordT h x y)*P.coordT h x y^2 =
      P.weight h x y*tg (P.coordT h x y) := by unfold tg;ring
  simp_rw [r]
  rw [integral_div,integral_sub ((it.const_mul _).div_const _) (ig.const_mul _),integral_div,
    integral_const_mul,integral_const_mul];rfl
#print axioms singleLap
end Gen.Par
