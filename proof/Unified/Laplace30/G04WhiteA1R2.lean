import Unified.Laplace30.OrderBranches
import Unified.Laplace30.WhitePass

/-! A1--A5, source-only. Gaussian branch of V8
continuum-decreasing-correlation. Actual original same-driver paths.
No new finite Dynkin, cutoff or semigroup premise. Pending Lean replay. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace Unified.Laplace30.DualOrder
open Local16 (SchemePath)
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12.DC30 (Tests)
universe u

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {W : WhiteNoise P F}
    {b : Fixed 2} {γ : ℝ} {T : ℝ≥0} {U : State → Paths.Process Ω}

/-- A1: the actual GridPass terminal probe equals the precise Tests
read at the same state, same cell index and same horizon.
GridEvolution.pass uses the converse conversion definitionally. -/
theorem gridpass_tests_read_R2 {Z : GridFamily Ω}
    (p : GridPass P U T Z) (μ : State) :
    Tests P (gridAt Z T μ) (U μ T) :=
  p.probes μ

end Unified.Laplace30.DualOrder
#print axioms Unified.Laplace30.DualOrder.gridpass_tests_read_R2
