import L14Increment.WhiteSteps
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

open WhiteSteps
variable {hw : 1/orderedAlpha none ≤ γ ∧ γ < 1}

theorem Extract.from_symbols {R : Rows none hw ν δ} {Q : ProbabilityMeasure Records}
    {φ : ℕ → ℕ} (e : Extract R Q φ)
    (hc : Compound auxiliaryIndex) (hq : Quadratic auxiliaryIndex) :
    Nonempty (RecoveredPair none γ ν δ (completion Q) (allPast Q) (project Q)) :=
  e.white
    (grid (P':=law none) (F':=past none) (fun n => R.upperDriver (φ n)) hc hq e.1
      (e.2.1.continuous_comp continuous_fst.snd))
    (grid (P':=law none) (F':=past none) (fun _ => madeDriver (source none)) hc hq e.1
      (e.2.1.continuous_comp continuous_snd.snd))

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Extract.from_symbols
