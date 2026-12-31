import Unified.BetaInversion.Final
import Generator5
import Scale5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Polynomial
def Tzero := if P.α = 2 then (id : (ℝ → ℝ) → ℝ → ℝ) else Unified.BetaInversion.T0 P.p
def ev (B : ℝ[X]) := fun x => B.eval x
theorem D_ev (B : ℝ[X]) : CertSign.D (ev B) = ev (Unified.BetaInversion.D B) := by
  funext x
  have h : deriv (ev B) x = B.derivative.eval x := (B.hasDerivAt x).deriv
  rw [CertSign.D,h]
  simp [ev,Unified.BetaInversion.D]
theorem sharp_ev (B : ℝ[X]) :
    P.sharp (ev B) = Unified.BetaInversion.omegaR P.p P.d P.Lambda B := by
  funext z
  rw [sharp,RB,CertSign.R,D_ev]
  rfl
theorem inversion (B : ℝ[X]) : P.Inverts P.Tzero (ev B) := by
  unfold Tzero
  split
  · exact P.gaussian ‹P.α = 2› _
  next h =>
    have hp : P.p < 1 := by unfold p;linarith [lt_of_le_of_ne P.a2 h]
    intro z hz
    rw [P.sharp_ev]
    have e := ((Unified.BetaInversion.beta_inversion_for_resolvent P.p P.pp hp).2.2
      P.d P.Lambda P.dp P.lp B).2.2 z hz
    rw [e.2,base,mul_assoc]
    rfl
#print axioms inversion
end Gen.Par
