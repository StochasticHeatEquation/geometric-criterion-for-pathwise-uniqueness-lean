import Finite6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h x : ℝ}
theorem coord_sq (hh : 0 < h) (x y : ℝ) :
    P.coordT h x y ^ 2 = P.c*(x-y)^2/h := by
  have hc := P.cp
  rw [coordT,mul_pow,Real.sq_sqrt (by positivity)]
  ring
theorem w_space (hh : 0 < h) (x y : ℝ) :
    HasDerivAt (fun r => P.weight h r y) (P.weight h x y * ((y-x)/h)) x := by
  have d := (((((hasDerivAt_id' x).sub_const y).pow 2).neg.div_const (2*h)).exp).const_mul
    (h^(-(P.k+1/2))*φ)
  convert d using 1
  · rfl
  unfold weight
  simp only [Pi.neg_apply,Pi.pow_apply]
  push_cast
  ring
theorem w_space2 (hh : 0 < h) (x y : ℝ) :
    HasDerivAt (fun r => P.weight h r y * ((y-r)/h))
      (P.weight h x y * (P.coordT h x y^2/P.c-1)/h) x := by
  have hc := P.cp
  convert (P.w_space hh x y).mul (((hasDerivAt_id' x).const_sub y).div_const h) using 1
  simp only [P.coord_sq hh]
  field_simp
  ring
theorem w_time (hh : 0 < h) (x y : ℝ) :
    HasDerivAt (fun r => P.weight r x y)
      (P.weight h x y * ((-P.k-1/2)+P.coordT h x y^2/(2*P.c))/h) h := by
  have hc := P.cp
  have d := (Real.hasDerivAt_rpow_const (x := h) (p := -(P.k+1/2)) (Or.inl hh.ne')).mul_const φ
  have e := ((hasDerivAt_const h (-(x-y)^2)).div ((hasDerivAt_id' h).const_mul 2) (by positivity)).exp
  convert d.mul e using 1
  · rfl
  simp only [Pi.div_apply]
  rw [P.coord_sq hh,weight,Real.rpow_sub hh,Real.rpow_one]
  field_simp
  ring
theorem coord_time (hh : 0 < h) (x y : ℝ) :
    HasDerivAt (fun r => P.coordT r x y) (-P.coordT h x y/(2*h)) h := by
  have hc := P.cp
  have e := ((hasDerivAt_const h P.c).div (hasDerivAt_id' h) hh.ne').sqrt (show P.c/h ≠ 0 by positivity)
  convert e.mul_const (y-x) using 1
  · rfl
  unfold coordT
  simp only [Pi.div_apply]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring
#print axioms w_space2
#print axioms w_time
#print axioms coord_time
end Gen.Par
