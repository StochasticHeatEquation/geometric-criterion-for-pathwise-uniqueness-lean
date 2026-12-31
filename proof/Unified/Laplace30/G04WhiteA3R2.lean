import Unified.Laplace30.G04WhiteA2R2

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

/-- A3: correlation for two initial states on ONE physical family
and ONE Gaussian grid family driven by the same original W.
The finite Gaussian sign and continuum limit are the already checked
AllWhite.continuous; no forward/dual semigroup is used here. -/
theorem white_same_pair_R2 (a : Admissible 2 γ) (ht : 0 < T)
    (h : Physical (.white W) b γ U) (Z : GridFamily Ω)
    (hZ : AllWhite W b γ Z) (μ ν : State) :
    ContinuousCorrelation P T ν (U (μ+ν)) (U μ) :=
  hZ.continuous a ht (white_read_actual_R2 a ht h Z hZ) μ ν

end Unified.Laplace30.DualOrder
#print axioms Unified.Laplace30.DualOrder.white_same_pair_R2
