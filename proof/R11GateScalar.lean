import R11GateOrder
import Unified.ClockCutoff
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Couple.Lip
open DS5.Box (area fld)
open DS5.Gauss (rect)
open scoped NNReal ENNReal
namespace DS5.L08Gate
set_option maxHeartbeats 1900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} {γ ξ : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}

def cutField (C : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (z : Ω) :=
  rect.carrier.indicator (fun p => C * slice H z p)

end DS5.L08Gate
