import L14Increment.ChargeJoint
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 640
set_option maxHeartbeats 220000

namespace Passage
theorem stage_joint (R : Rows i hg ν δ) (n : ℕ) (f : Resolve.Probe) (r : ℝ) :
    Measurable (fun z : ℝ × Base i => R.test n f r z.1.toNNReal z.2) := by
  have hx : Paths.PredictableField (past i).predictable (R.top n) := stage_pred _ _ _ _ _ _
  have hu : Paths.PredictableField (past i).predictable (R.low n) := stage_pred _ _ _ _ _ _
  exact Real.measurable_exp.comp (((head_joint (ν+δ) (n+2) hx f r).sub
    (head_joint ν (n+2) hu f r)).neg.sub (charge_joint (row i n) γ hx hu f r))


end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.stage_joint
