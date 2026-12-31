import L14Increment.StableActual
import L14Increment.WhiteCompound
import L14Increment.WhiteQuadratic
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

open Marked

theorem verified_law (i : Option Stable.Index) : SideLaw i := by
  cases i with
  | none => exact ⟨WhiteSteps.compound auxiliaryIndex,WhiteSteps.auxiliary_quadratic⟩
  | some b => exact read_law b

theorem Rows.all_physical (R : Rows i hg ν δ) : R.Realized :=
  R.from_white (WhiteSteps.compound auxiliaryIndex) WhiteSteps.auxiliary_quadratic

theorem joint_physical (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ν δ : FM) :
    ∃ (R : Rows i hg ν δ) (Γ : Type) (_ : MeasurableSpace Γ)
      (Q : Measure Γ) (_ : IsProbabilityMeasure Q) (_ : Q.IsComplete)
      (Z : Γ → Full) (hz : Measurable Z) (φ : ℕ → ℕ),
      StrictMono φ ∧
      TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law i) Q ∧
      Nonempty (RecoveredPair i γ ν δ Q (usual Q (history (source i) hz)) (Prod.fst ∘ Z)) := by
  obtain ⟨R⟩ := rows_exist i hg ν δ
  exact ⟨R,R.all_physical⟩

theorem ordered_pair (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ν δ : FM) (nv : ν ≠ 0) : Nonempty (OrderedWeakPair.{0} i γ ν δ) :=
  weak_pair i hg ν δ nv (verified_law i)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.verified_law
#print axioms SHEUnified.L14Increment.Rows.all_physical
#print axioms SHEUnified.L14Increment.joint_physical
#print axioms SHEUnified.L14Increment.ordered_pair
