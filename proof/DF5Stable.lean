import ComparisonInputs
import Unified.Local20.WindowGeometry

/-! Transfer the physical same-marked-PRM theorem directly to the production
    comparison definitions.  This module needs neither a spectral law nor an
    ordered family.  The cutoff is strictly positive and independent of μ. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

variable [F.IsRightContinuous] [F.IsComplete P]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {ν : FiniteMeasure ℝ}

def cutoff (a : Stable.Index) := Local20.threshold a.val (Local20.stableCost a)

theorem cutoff_pos (a : Stable.Index) : 0 < cutoff a :=
  Local20.threshold_pos _ _

/-- The same heat weight, slab, starting signed measure, and capped slope
    occur in both definitions. The fields may have different finite starts. -/
theorem stable_witness (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v) (hh : 0 < h) (hs : 400*h < s) (x : ℝ) :
    let k := SHEClosed.Joint.scaling a.val γ
    linearWitness P F (differenceField u v k h s x) (heatField X Y k h s x)
      (rawClock u v a.val γ (cutoff a) k h s x) (s-400*h).toNNReal s.toNNReal
      a.val (Local20.errorCost (Local20.stableCost a)) := by
  have hs' : 0 ≤ s := by linarith
  have hw := Local20.Window.real_window px py hs' hh x
    (Local20.Window.exponent_balance a px.admissible.2) (cutoff_pos a) le_rfl
  exact (Local20.Window.witness_iff (P := P) (F := F) _ _ _ _ _ _ _).mpr hw

theorem stable_linear (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v) :
    linearInput P F X Y u v a.val γ (cutoff a) (SHEClosed.Joint.scaling a.val γ) :=
  Local20.Window.linear_input px py (cutoff_pos a) le_rfl

theorem stable_comparison (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v)
    {Φ : FiniteMeasure ℝ → ℝ}
    (rig : rigidityInput P F Φ X Y u v γ (SHEClosed.Joint.scaling a.val γ) ρ) :
    comparisonInputs P F Φ X Y u v a.val γ ρ :=
  ⟨⟨cutoff a,cutoff_pos a,stable_linear px py⟩,rig⟩

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.cutoff_pos
#print axioms CriticalGeometry.DF5.cutoff_pos
#check @CriticalGeometry.DF5.stable_witness
#print axioms CriticalGeometry.DF5.stable_witness
#check @CriticalGeometry.DF5.stable_linear
#print axioms CriticalGeometry.DF5.stable_linear
#check @CriticalGeometry.DF5.stable_comparison
#print axioms CriticalGeometry.DF5.stable_comparison
