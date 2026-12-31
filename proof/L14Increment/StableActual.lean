import L14Increment.ReadVerified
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
variable {hs : 1/orderedAlpha (some a) ≤ γ ∧ γ < 1}

theorem Rows.stable_physical (R : Rows (some a) hs ν δ) : R.Realized :=
  R.stable_realized (read_law a)

theorem stable_joint (a : Stable.Index) (hs : 1/a.val ≤ γ ∧ γ < 1)
    (ν δ : FM) :
    ∃ (R : Rows (some a) hs ν δ) (Γ : Type) (_ : MeasurableSpace Γ)
      (Q : Measure Γ) (_ : IsProbabilityMeasure Q) (_ : Q.IsComplete)
      (Z : Γ → Full) (hz : Measurable Z) (φ : ℕ → ℕ),
      StrictMono φ ∧
      TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law (some a)) Q ∧
      Nonempty (RecoveredPair (some a) γ ν δ Q (usual Q (history a hz)) (Prod.fst ∘ Z)) := by
  obtain ⟨R⟩ := rows_exist (some a) hs ν δ
  exact ⟨R,R.stable_physical⟩

theorem stable_pair (a : Stable.Index) (hs : 1/a.val ≤ γ ∧ γ < 1)
    (ν δ : FM) (nv : ν ≠ 0) : Nonempty (OrderedWeakPair.{0} (some a) γ ν δ) :=
  weak_pair (some a) hs ν δ nv (read_law a)

theorem stable_above_pair (a : Stable.Index) (hl : 1 < a.val*γ) (hu : γ < 1)
    (ν δ : FM) (nv : ν ≠ 0) : Nonempty (OrderedWeakPair.{0} (some a) γ ν δ) :=
  stable_pair a ⟨(div_le_iff₀ (zero_lt_one.trans a.property.1)).mpr
    (by rw [mul_comm]; exact hl.le),hu⟩ ν δ nv

theorem Rows.from_white (R : Rows i hg ν δ)
    (hc : WhiteSteps.Compound auxiliaryIndex) (hq : WhiteSteps.Quadratic auxiliaryIndex) :
    R.Realized := by
  cases i with
  | none => exact R.white_realized hc hq
  | some b => exact R.stable_physical

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Rows.stable_physical
#print axioms SHEUnified.L14Increment.stable_joint
#print axioms SHEUnified.L14Increment.stable_pair
#print axioms SHEUnified.L14Increment.stable_above_pair
#print axioms SHEUnified.L14Increment.Rows.from_white
