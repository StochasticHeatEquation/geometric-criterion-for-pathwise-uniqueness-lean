import L14Increment.PhysicalLimit
import L14Increment.Above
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

set_option synthInstance.maxSize 1200

open Marked WhiteSteps

def SideLaw : Option Stable.Index → Prop
  | none => Compound auxiliaryIndex ∧ Quadratic auxiliaryIndex
  | some a => ReadLaw a

theorem Rows.physical (R : Rows i hg ν δ) (h : SideLaw i) : R.Realized := by
  cases i with
  | none => exact R.white_realized h.1 h.2
  | some a => exact R.stable_realized h

/-- The two physical solutions and their ordered difference, before the
    heat-test limiting argument. This does not assert the tilt equation. -/
theorem weak_pair (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ν δ : FM) (nv : ν ≠ 0) (h : SideLaw i) :
    Nonempty (OrderedWeakPair.{0} i γ ν δ) := by
  obtain ⟨R⟩ := rows_exist i hg ν δ
  obtain ⟨Γ,mΓ,Q,pQ,cQ,Z,hz,φ,hφ,lim,⟨w⟩⟩ := R.physical h
  exact ⟨w.pair nv⟩

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.SideLaw
#print axioms SHEUnified.L14Increment.Rows.physical
#print axioms SHEUnified.L14Increment.weak_pair
