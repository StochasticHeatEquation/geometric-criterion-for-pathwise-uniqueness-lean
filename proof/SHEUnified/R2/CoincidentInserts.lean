import Unified.Theory10.InsertPast

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10
open Classical

/-- Mass of the entire batch at a time. In particular it is zero if no
index is present. No enumeration of the union of the two lists is fixed. -/
def impulseAt
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) (ω : Ω) (r : WithTop ℝ≥0) : FiniteMeasure ℝ :=
  ∑ i, if r = I.time i ω then I.mass i ω else 0

theorem impulse_at_known
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    Measurable[hτ.measurableSpace] (fun ω => impulseAt I ω (τ ω)) := by
  have hi (i : Fin n) : Measurable[hτ.measurableSpace]
      (fun ω => if τ ω = I.time i ω then I.mass i ω else 0) := by
    have e := hτ.measurableSet_eq_stopping_time (I.stop i)
    have h := Inserts.visible (I.stop i) hτ e
      (fun ω h => (show τ ω = I.time i ω from h).ge) (I.known i)
    have eq : (fun ω => if τ ω = I.time i ω then I.mass i ω else 0) =
        {ω | τ ω = I.time i ω}.indicator (I.mass i) := by
      funext ω
      by_cases he : τ ω = I.time i ω <;> simp [he]
    rw [eq]
    exact h
  have h : Measurable[hτ.measurableSpace] (fun ω => (impulseAt I ω (τ ω)).toMeasure) := by
    simp only [impulseAt,FiniteMeasure.toMeasure_sum]
    apply Finset.measurable_fun_sum
    intro i _
    exact measurable_subtypeVal.comp (hi i)
  exact h.subtype_mk

theorem impulse_at_absent
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) {ω : Ω} {r : WithTop ℝ≥0} (h : ¬ ∃ i, r = I.time i ω) :
    impulseAt I ω r = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (fun e => h ⟨i,e⟩)

/-- Select the first index of a tie only to encode a single aggregate
as another stopping-time batch. This does not change the order of noise
and insertion. -/
def firstInBatch
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) (i : Fin n) : Set Ω :=
  {ω | ∀ j, j < i → I.time i ω ≠ I.time j ω}

theorem first_in_batch_known
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) (i : Fin n) :
    MeasurableSet[(I.stop i).measurableSpace] (firstInBatch I i) := by
  unfold firstInBatch
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact ((I.stop i).measurableSet_eq_stopping_time (I.stop j)).compl

theorem unique_first_in_batch
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) {ω : Ω} {r : WithTop ℝ≥0} (h : ∃ i, r = I.time i ω) :
    ∃! i, r = I.time i ω ∧ ω ∈ firstInBatch I i := by
  let s := Finset.univ.filter fun i => r = I.time i ω
  have em (i) : i ∈ s ↔ r = I.time i ω := by simp [s]
  have hn : s.Nonempty := h.imp fun i e => (em i).mpr e
  let i := s.min' hn
  have hi : r = I.time i ω := (em i).mp (s.min'_mem hn)
  have le (j) (he : r = I.time j ω) : i ≤ j := s.min'_le j ((em j).mpr he)
  refine ⟨i,⟨hi,?_⟩,?_⟩
  · intro j hj hj'
    exact (le j (hi.trans hj')).not_gt hj
  intro j hj
  exact (le j hj.1).eq_or_lt.elim Eq.symm
    (fun hlt => False.elim (hj.2 i hlt (hj.1.symm.trans hi)))

def aggregateOn
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) (μ : Ω → WithTop ℝ≥0 → FiniteMeasure ℝ)
    (hm : ∀ i, Measurable[(I.stop i).measurableSpace] (fun ω => μ ω (I.time i ω))) :
    Inserts F n where
  time := I.time
  stop := I.stop
  mass := fun i => (firstInBatch I i).indicator (fun ω => μ ω (I.time i ω))
  known := fun i => (hm i).indicator (first_in_batch_known I i)

theorem aggregate_at
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) (μ : Ω → WithTop ℝ≥0 → FiniteMeasure ℝ)
    (hm : ∀ i, Measurable[(I.stop i).measurableSpace] (fun ω => μ ω (I.time i ω)))
    (ω : Ω) (r : WithTop ℝ≥0) :
    impulseAt (aggregateOn I μ hm) ω r =
      if ∃ i, r = I.time i ω then μ ω r else 0 := by
  by_cases h : ∃ i, r = I.time i ω
  · rw [ite_eq_left h]
    obtain ⟨i,⟨hi,hfirst⟩,hu⟩ := unique_first_in_batch I h
    change (∑ j, if r = I.time j ω then
      (firstInBatch I j).indicator (fun w => μ w (I.time j w)) ω else 0) = μ ω r
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [ite_eq_left hi,indicator_of_mem hfirst,hi]
    intro j _ hj
    by_cases he : r = I.time j ω
    · have hnot : ω ∉ firstInBatch I j := fun h' => hj (hu j ⟨he,h'⟩)
      rw [ite_eq_left he,indicator_of_notMem hnot]
    exact ite_eq_right he
  rw [ite_eq_right h]
  exact impulse_at_absent _ h

/-- Replacing all coincident measures by their sum at one index preserves
the entire family of measures, pathwise and simultaneously at all times. -/
theorem collapse_impulses
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) :
    ∃ J : Inserts F n, J.time = I.time ∧
      (∀ ω r, impulseAt J ω r = impulseAt I ω r) ∧
      ∀ ω i, ω ∉ firstInBatch I i → J.mass i ω = 0 := by
  let h := fun i => impulse_at_known I (I.stop i)
  refine ⟨aggregateOn I (impulseAt I) h,rfl,?_,?_⟩
  · intro ω r
    rw [aggregate_at]
    split
    · rfl
    next hn => exact (impulse_at_absent I hn).symm
  intro ω i hi
  exact indicator_of_notMem hi (fun w => impulseAt I w (I.time i w))

end SHEUnified.R2
