import Unified.Laplace30.G04WhiteA3R2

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

/-- A4: remove the selected versions of the two starts by their
pathwise uniqueness on the original common filtered space.
Only the two fixed starts occur in the probability-one intersection. -/
theorem white_continuous_original_R2 (a : Admissible 2 γ) (ht : 0 < T)
    {μ ν : State} {X Y : Paths.Process Ω} {v w : Paths.Field Ω}
    (hx : SchemePath (.white W) b.scheme γ (μ+ν) X v)
    (hy : SchemePath (.white W) b.scheme γ μ Y w) :
    ContinuousCorrelation P T ν X Y := by
  obtain ⟨U,hU⟩ := physical_exists (.white W) b a
  obtain ⟨Z,hZ⟩ := all_white_exists W b a
  exact hU.versions hx hy (white_same_pair_R2 a ht hU Z hZ μ ν)

end Unified.Laplace30.DualOrder
#print axioms Unified.Laplace30.DualOrder.white_continuous_original_R2
