import Unified.Laplace30.G04WhiteA1R2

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

/-- A2: WhiteRead for every actually constructed AllWhite family.
No fixed-time continuous density or extra smooth trace is supplied. -/
theorem white_read_actual_R2 (a : Admissible 2 γ) (ht : 0 < T)
    (h : Physical (.white W) b γ U) :
    WhiteRead W b γ U T := by
  intro Z hZ μ
  exact gridpass_tests_read_R2
    (Unified.Laplace30.WhiteGrid.actual_pass ht a (hZ.at T) h) μ

end Unified.Laplace30.DualOrder
#print axioms Unified.Laplace30.DualOrder.white_read_actual_R2
