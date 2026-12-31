import IBP7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (α : Unified.Stable.Index)

theorem powSplit {x : ℝ} (hx : 0 < x) :
    x^(2-α.val) = x^(1-α.val)*x := by
  rw [show 2-α.val=1-α.val+1 by ring,rpow_add hx,rpow_one]
theorem xy {x : ℝ} (hx : 0 < x) : x*yy x = 1-yy x := by unfold yy;field_simp;ring
theorem prefD {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun v => v^(2-α.val)*yy v)
      (x^(1-α.val)*yy x*((2-α.val)-(1-yy x))) x := by
  have h := (Real.hasDerivAt_rpow_const (x := x) (p := 2-α.val) (Or.inl hx.ne')).mul (dy hx)
  convert h using 1
  rw [show 2-α.val-1=1-α.val by ring,powSplit α hx,← xy hx]
  ring

theorem auxD (hz : 0 < z) (hb : ContDiff ℝ ∞ b) (a c e : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (P.aux α b z a c e) (transformed α (P.sharp b) z a c e x -
      P.mainK α b z a c e x) x := by
  have hs : 0 < z*(1+x) := by positivity
  have h := (prefD α hx).mul (((((dy hx).const_add α.val).const_mul e).mul (P.pullD hz hb hx)).add
    ((((dy hx).const_mul e).const_sub (c+e-a)).mul ((P.pullD hz (Ds hb) hx).const_mul P.d)))
  convert h using 1
  · rfl
  unfold transformed mainK ker
  dsimp only [Pi.add_apply,Pi.mul_apply]
  rw [← delta_twice (P.sharp_dd hb hs),show delta = δ from rfl,P.sharpδδ hb hs,P.sharpδ hb hs,
      powSplit α hx]
  have hh := algebra α.val a c e (P.sharp b (z*(1+x))) (P.d*P.sharp (D b) (z*(1+x)))
    (P.d^2*P.sharp (D (D b)) (z*(1+x))) (yy x)
  rw [← xy hx] at hh
  rw [← xy hx]
  simp only [div_eq_mul_inv,yy,one_mul] at hh ⊢
  linear_combination x^(1-α.val)*(1+x)⁻¹ * -hh
#print axioms auxD
end Gen.Par
