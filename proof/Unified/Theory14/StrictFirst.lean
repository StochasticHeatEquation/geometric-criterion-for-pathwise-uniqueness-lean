import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Countably many candidate centres at one level. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace Unified.Theory14.StrictVisits

variable {Ω : Type*}

open Classical in
def first (A : ℕ → Set Ω) (ω : Ω) : Option ℕ :=
  if h : ∃ k, ω ∈ A k then some (Nat.find h) else none

variable {A : ℕ → Set Ω} {ω : Ω} {k : ℕ}

theorem first_some : first A ω = some k ↔ ω ∈ A k ∧ ∀ j < k, ω ∉ A j := by
  classical
  rw [first]
  split
  · rw [Option.some.injEq,Nat.find_eq_iff]
  · next h => exact iff_of_false (by simp) (fun he => h ⟨k,he.1⟩)

theorem first_none : first A ω = none ↔ ∀ k, ω ∉ A k := by
  classical
  simp [first]

theorem first_exists : (∃ k, first A ω = some k) ↔ ∃ k, ω ∈ A k := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,(first_some.mp h).1⟩
  · intro h
    classical
    exact ⟨Nat.find h,by rw [first,dite_eq_left h]⟩

variable [m : MeasurableSpace Ω]

scoped instance optionMeasurable : MeasurableSpace (Option ℕ) := ⊤

theorem first_fibre (ha : ∀ k, MeasurableSet (A k)) (j : Option ℕ) :
    MeasurableSet (first A ⁻¹' {j}) := by
  cases j with
  | none =>
    have e : first A ⁻¹' {none} = (⋃ k, A k)ᶜ := by
      ext ω
      simp [first_none]
    rw [e]
    exact (MeasurableSet.iUnion ha).compl
  | some k =>
    have e : first A ⁻¹' {some k} = A k ∩ (⋃ j < k, A j)ᶜ := by
      ext ω
      simp [first_some]
    rw [e]
    exact (ha k).inter (MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => ha j).compl

theorem first_measurable (ha : ∀ k, MeasurableSet (A k)) : Measurable (first A) :=
  measurable_to_countable fun _ => first_fibre ha _

theorem qualifies_measurable (ha : ∀ k, MeasurableSet (A k)) :
    MeasurableSet {ω | ∃ k, ω ∈ A k} := by
  rw [show {ω | ∃ k, ω ∈ A k} = ⋃ k, A k by ext; simp]
  exact MeasurableSet.iUnion ha

theorem past_first {F : Filtration ℕ m} {C : ℕ → ℕ → Set Ω}
    (ha : ∀ i k, MeasurableSet[F i] (C i k)) (i : ℕ) : Measurable[F i] (first (C i)) :=
  first_measurable (m := F i) (ha i)

end Unified.Theory14.StrictVisits
