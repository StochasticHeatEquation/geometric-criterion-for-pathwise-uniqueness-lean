import R11GateScalar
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

open Unified.Local16.Strong (Fixed)
def LinearMild [G.IsComplete P] [G.IsRightContinuous] (W : WhiteNoise P G)
    (a : Fixed 2) (γ : ℝ) (u v : Paths.Field Ω) : Prop :=
  Group16Stop.Mild P G 1 (spatialDomain none) (stableHeat none)
    (fun _ => 0) (asSource 1 (forcing a.ξ γ v) (zeroAtoms G)) 0 (diff u v)
      (Group16Stop.white W (stableHeat none) 1 (coeff a γ u v) (diff u v))

end DS5.L08Gate
