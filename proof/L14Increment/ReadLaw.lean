import L14Increment.RichLaw
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
open Marked
namespace Marked

/-- Single-driver, finite-level joint distribution, including every count
window, with exactly the physical truncated layer. -/
def ReadLaw (a : Stable.Index) : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (D : MarkedPRM a P F) (n : ℕ),
    P.map (fun ω => (counts D ω,Limit.raw D (row (some a) n).layer ω)) =
    (sourceLaw a).map (fun ω => (counts (madeDriver a) ω,
      Limit.raw (madeDriver a) (row (some a) n).layer ω))

def Linked (a : Stable.Index) (P : Measure Ω) (C : Ω → Counts) (Z : Ω → Tight.State) : Prop :=
  P.map (fun ω => (C ω,(Z ω).2)) =
    (sourceLaw a).map (fun ω => (counts (madeDriver a) ω,Limit.stable (madeDriver a) ω))

end Marked

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.ReadLaw
#print axioms SHEUnified.L14Increment.Marked.Linked
