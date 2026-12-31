import TriHeatOriginalWhite
import TriHeatDualBridge
import TriHeatAfterWhite

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]
    {R : Twice P → Δ} {κ : Kernel Ω (Space × Δ)} [IsMarkovKernel κ]

/-- Same inputs as the Gaussian approximation theorem; the output adds
the weak increment under the enlarged filtration with the common process. -/
theorem original_white_paths {W : WhiteNoise P F}
    (s : Gaussian.WeakSolution W γ μ Z u) (ν : FiniteMeasure ℝ) :
    WhiteRecovered s ν :=
  (original_white s ν).recover (heat_test ν)


end SHEUnified.TriHeat
end
