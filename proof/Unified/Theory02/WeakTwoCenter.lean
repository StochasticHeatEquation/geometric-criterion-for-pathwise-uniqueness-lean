import Unified.Theory02.WhiteStage
import Unified.Theory01.JumpStage
import Actual.FullSolution
import DriverSquare
import TraceEvents
import ScaledDrivers
import UnitWeights
import SpliceLaw
import TwoCentre

open MeasureTheory Set Unified SheTheorem Unified.Stable
open SHEClosed.Actual SHEClosed.Joint CriticalGeometry
open scoped NNReal ENNReal

namespace Unified.Theory02
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Paths.Process Ω} {Φ : FiniteMeasure ℝ → ℝ} {ρ T : ℝ}

/-- The two densities are evaluated on the same sample. The constant is
chosen before the scale and both distinct centres in the interval. -/
theorem two_center_boundary_density {k : ℝ} :
    twoCentreInput P Φ X k ρ T ↔
      ∀ l r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ T/2 →
        ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≠ y →
          (∫⁻ w, boundaryDensity Φ X k ρ T h w x * boundaryDensity Φ X k ρ T h w y ∂P) ≤
            ENNReal.ofReal (C * (min (max h (|x-y|^2)) 1) ^ (-ρ)) := Iff.rfl

variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {μ : FiniteMeasure ℝ} {u : Paths.Field Ω}
    {γ A D θ : ℝ}

/-- The auxiliary atomic stages live in Type 0. The estimates and the
half-scale identity both use the original white kernel in Type v. -/
theorem weak_two_center_moment_white {W : WhiteNoise P F}
    (weak : Gaussian.WeakSolution W γ μ X u) (hμ : μ ≠ 0) (ht : 0 < T)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (mf : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (hw : fiveWeights (Shift.whiteKernel.{v} weak.admissible) (scaling 2 γ) ρ A)
    (eigen : ∀ ν, unitQ (Shift.whiteKernel.{v} weak.admissible)
      (scaling 2 γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν) :
    twoCentreInput P Φ X (scaling 2 γ) ρ T := by
  have sol := (Regularity.gaussian_iff hμ).mpr weak
  have ex := WhiteTerminal.existence.{v} weak.admissible
  have joint : spliceInput P F Φ X (scaling 2 γ) T :=
    whiteSpliceOfStages sol mf dom ex fun _ hh _ =>
      WhiteTerminal.half_approximation.{v,0} Tight.auxiliaryIndex weak.admissible hh
  have mean := gaussianBackwardHeat weak
  have cov := covarianceFromSplice mean mf dom hθ reg joint
  have tr := Shift.white_transition sol
  have z := whiteZoomKernel W weak.admissible ex
  have steps := fromFiveWeights sol.paths.adapted sol.paths.initial mean tr z hw T
  have profiles := (fourToProfiles (powersToFour ht (stepsToPowers sol.paths steps))).1
  have half := halfFromEigen sol.paths.adapted sol.paths.initial mean tr z mf dom eigen T
  exact twoCentreFromCovariance sol.paths mf dom ht hr (by linarith) profiles half cov

/-- The jump splice uses the original index, including the endpoint αγ = 1. -/
theorem weak_two_center_moment_jump {δ : Index} {N : MarkedPRM δ P F}
    (weak : LocalWeakSolution N γ μ X u) (hμ : μ ≠ 0) (ht : 0 < T)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (mf : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (hw : fiveWeights (Shift.jumpKernel.{v} (b:=δ) weak.admissible) (scaling δ.val γ) ρ A)
    (eigen : ∀ ν, unitQ (Shift.jumpKernel.{v} (b:=δ) weak.admissible)
      (scaling δ.val γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν) :
    twoCentreInput P Φ X (scaling δ.val γ) ρ T := by
  have sol := (Regularity.stable_iff hμ).mpr weak
  have ex := Theory01.JumpTerminal.existence.{v} (δ:=δ) weak.admissible
  have joint := Theory01.JumpTerminal.splice (t:=T) sol mf dom
  have mean := stableBackwardHeat weak
  have cov := covarianceFromSplice mean mf dom hθ reg joint
  have tr := Shift.jump_transition sol
  have z := jumpZoomKernel N weak.admissible ex
  have steps := fromFiveWeights sol.paths.adapted sol.paths.initial mean tr z hw T
  have profiles := (fourToProfiles (powersToFour ht (stepsToPowers sol.paths steps))).1
  have half := halfFromEigen sol.paths.adapted sol.paths.initial mean tr z mf dom eigen T
  exact twoCentreFromCovariance sol.paths mf dom ht hr (by linarith) profiles half cov

end Unified.Theory02

#check @SHEClosed.Actual.Regularity.gaussian_iff
#print axioms SHEClosed.Actual.Regularity.gaussian_iff
#check @SHEClosed.Actual.Regularity.stable_iff
#print axioms SHEClosed.Actual.Regularity.stable_iff
#check @Unified.Theory02.WhiteTerminal.existence
#print axioms Unified.Theory02.WhiteTerminal.existence
#check @Unified.Theory02.WhiteTerminal.half_approximation
#print axioms Unified.Theory02.WhiteTerminal.half_approximation
#check @Unified.Theory01.JumpTerminal.existence
#print axioms Unified.Theory01.JumpTerminal.existence
#check @Unified.Theory01.JumpTerminal.splice
#print axioms Unified.Theory01.JumpTerminal.splice
#check @Unified.Shift.white_transition
#print axioms Unified.Shift.white_transition
#check @Unified.Shift.jump_transition
#print axioms Unified.Shift.jump_transition
#check @CriticalGeometry.whiteSpliceOfStages
#print axioms CriticalGeometry.whiteSpliceOfStages
#check @CriticalGeometry.gaussianBackwardHeat
#print axioms CriticalGeometry.gaussianBackwardHeat
#check @CriticalGeometry.stableBackwardHeat
#print axioms CriticalGeometry.stableBackwardHeat
#check @CriticalGeometry.whiteZoomKernel
#print axioms CriticalGeometry.whiteZoomKernel
#check @CriticalGeometry.jumpZoomKernel
#print axioms CriticalGeometry.jumpZoomKernel
#check @CriticalGeometry.covarianceFromSplice
#print axioms CriticalGeometry.covarianceFromSplice
#check @CriticalGeometry.fromFiveWeights
#print axioms CriticalGeometry.fromFiveWeights
#check @CriticalGeometry.stepsToPowers
#print axioms CriticalGeometry.stepsToPowers
#check @CriticalGeometry.powersToFour
#print axioms CriticalGeometry.powersToFour
#check @CriticalGeometry.fourToProfiles
#print axioms CriticalGeometry.fourToProfiles
#check @CriticalGeometry.halfFromEigen
#print axioms CriticalGeometry.halfFromEigen
#check @CriticalGeometry.twoCentreFromCovariance
#print axioms CriticalGeometry.twoCentreFromCovariance
#check @CriticalGeometry.boundaryDensity
#print axioms CriticalGeometry.boundaryDensity
#check @CriticalGeometry.twoCentreInput
#print axioms CriticalGeometry.twoCentreInput
#check @Unified.Theory02.weak_two_center_moment_white
#print axioms Unified.Theory02.weak_two_center_moment_white
#check @Unified.Theory02.weak_two_center_moment_jump
#print axioms Unified.Theory02.weak_two_center_moment_jump
#check @Unified.Theory02.two_center_boundary_density
#print axioms Unified.Theory02.two_center_boundary_density
