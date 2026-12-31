import Coordinates5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (A : Suite)

variable (M : Stats)
def BG := ((1+P.c)*M.T-P.c*M.G)/2
def BC := P.c*(119/100)^2*M.C-2*P.c*(119/100)*M.D+M.U/2
def action (σ : ℝ) (b : ℝ → ℝ) (v : ℝ) := (P.k+σ)*P.RB b v + P.k*P.d*P.RB (D b) v
def drift (σ v : ℝ) :=
  P.action σ A.S v + (1-M.m/P.c)/2 * P.RB (A.B+A.F) v -
    P.d*M.u/(2*P.c)*P.RB (D A.F) v + M.C*P.action σ A.J v +
    P.BC M*P.RB A.J v + M.G*P.action σ A.W v + P.BG M*P.RB A.W v
def shape (σ v : ℝ) := P.drift A M σ v + P.noiseN A M v

theorem addRB (hv : v ∈ Icc (0:ℝ) 1) :
    P.RB (A.B+A.F) v = P.RB A.B v + P.RB A.F v := by
  have e : D (A.B+A.F) = D A.B + D A.F := by
    funext x
    simp only [D,Pi.add_apply,deriv_add (A.hB.differentiable (by simp) x)
      (A.hF.differentiable (by simp) x)]
    ring
  have h := integral_add (P.int_shift (Ds A.hB).continuous hv)
    (P.int_shift (Ds A.hF).continuous hv)
  unfold RB R
  rw [e]
  simp only [shift,Pi.add_apply,mul_add] at h ⊢
  rw [h]
  ring

theorem heat (hz : 0 < z) (σ : ℝ) :
    P.k*z*P.gradient A z M.G M.C +
    (P.k*z*M.G+z*P.BG M)*P.sharp A.W z +
    (2*P.k*z^2*M.C+z^2*P.BC M)*(P.sharp A.J z/z) +
    σ*(z*P.sharp A.S z + z*P.sharp A.J z*M.C + z*P.sharp A.W z*M.G) -
    z/2*(M.m/P.c-1)*(P.sharp A.B z+P.sharp A.F z) -
    z*P.d*M.u/(2*P.c)*P.sharp (D A.F) z = z*P.Ω z*P.drift A M σ (P.v z) := by
  rw [drift,P.addRB A (P.vr hz.le)]
  unfold gradient action sharp
  have hc := P.cp
  field_simp
  ring
#print axioms heat
end Gen.Par
