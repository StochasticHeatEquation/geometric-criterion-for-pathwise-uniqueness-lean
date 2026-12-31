import Local6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h : ℝ}
theorem kernelTime (hh : 0 < h) (x y w : ℝ) :
    HasDerivAt (fun r => Unified.Theory08.K (P.coordT r x y) (P.coordT r x w))
      (width (P.coordT h x y) (P.coordT h x w)/(2*h)) h := by
  have e (r : ℝ) : |P.coordT r x y-P.coordT r x w| = P.coordT r 0 |y-w| := by
    unfold coordT
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg (sqrt_nonneg _),sub_zero]
  unfold width Unified.Theory08.K
  simp_rw [e]
  convert ((P.coord_time hh 0 |y-w|).const_mul (-(119/100))).exp using 1
  ring
theorem gTime (hh : 0 < h) (x y : ℝ) :
    HasDerivAt (fun r => g (P.coordT r x y)) (tg (P.coordT h x y)/(2*h)) h := by
  convert (((P.coord_time hh x y).pow 2).neg.div_const 2).exp using 1
  · rfl
  simp only [tg,g,Pi.neg_apply,Pi.pow_apply]
  push_cast
  ring
theorem singleTime (hh : 0 < h) (x y : ℝ) :
    HasDerivAt (fun r => P.weight r x y * g (P.coordT r x y))
      (P.weight h x y * ((-P.k-1/2)*g (P.coordT h x y) +
        (1+P.c)*tg (P.coordT h x y)/(2*P.c))/h) h := by
  have hc := P.cp
  convert (P.w_time hh x y).mul (P.gTime hh x y) using 1
  unfold tg
  field_simp
  ring
theorem pairTime (hh : 0 < h) (x y w : ℝ) :
    let t := P.coordT h x y
    let s := P.coordT h x w
    HasDerivAt (fun r => P.weight r x y * P.weight r x w *
      Unified.Theory08.K (P.coordT r x y) (P.coordT r x w))
      (P.weight h x y * P.weight h x w * ((-2*P.k-1)*Unified.Theory08.K t s +
        pairM t s/(2*P.c)+width t s/2)/h) h := by
  have hc := P.cp
  dsimp only
  convert ((P.w_time hh x y).mul (P.w_time hh x w)).mul (P.kernelTime hh x y w) using 1
  simp only [Pi.mul_apply,pairM]
  field_simp
  ring
#print axioms pairTime
#print axioms singleTime
end Gen.Par
