import Beta7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (α : Unified.Stable.Index)
def yy (x : ℝ) := 1/(1+x)
def aux (b : ℝ → ℝ) (z a c e x : ℝ) :=
  let y := yy x
  let s := z*(1+x)
  x^(2-α.val)*y * (e*(α.val+y)*P.sharp b s + (c+e-a-e*y)*(P.d*P.sharp (D b) s))
def mainK (b : ℝ → ℝ) (z a c e x : ℝ) :=
  a*P.d^2*ker α z (P.sharp (D (D b))) x +
    (α.val*c-(α.val-1)*a)*P.d*ker α z (P.sharp (D b)) x +
    e*α.val*(α.val-1)*ker α z (P.sharp b) x

theorem pullD (hz : 0 < z) (hb : ContDiff ℝ ∞ b) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r => P.sharp b (z*(1+r)))
      (yy x*(P.d * P.sharp (D b) (z*(1+x)))) x := by
  convert (P.sharp_diff hb (show 0 < z*(1+x) by positivity)).comp x
    (((hasDerivAt_id' x).const_add 1).const_mul z) using 1
  · rfl
  unfold yy
  field_simp
theorem dy {x : ℝ} (hx : 0 < x) : HasDerivAt yy (-(yy x)^2) x := by
  convert (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).const_add 1) (by positivity) using 1
  · rfl
  simp [yy,div_eq_mul_inv]
theorem algebra (A a c e u v w y : ℝ) :
    ((2-A)-(1-y))*(e*(A+y)*u+(c+e-a-e*y)*v) +
    (1-y)*(e*(-y*u+(A+y)*v)+(e*y*v+(c+e-a-e*y)*w)) =
    ((w-v)*Unified.Theory08.weight a c e y + 2*v*speed c e y + 2*e*y^2*u) -
    (a*w+(A*c-(A-1)*a)*v+e*A*(A-1)*u) := by
  unfold Unified.Theory08.weight speed
  ring
#print axioms algebra
end Gen.Par
