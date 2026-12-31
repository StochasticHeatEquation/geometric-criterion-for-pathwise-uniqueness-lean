import SHEUnified.R2.ImpulseExcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10
open Classical

def afterInserts
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (s : ℝ≥0) (I : Inserts F n) : Inserts F n where
  time := I.time
  stop := I.stop
  mass i := {ω | (s : WithTop ℝ≥0) < I.time i ω}.indicator (I.mass i)
  known i := by
    refine (I.known i).indicator ?_
    have eq : {ω | (s : WithTop ℝ≥0) < I.time i ω} =
        {ω | I.time i ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
      ext ω
      change (s : WithTop ℝ≥0) < I.time i ω ↔ ¬ I.time i ω ≤ (s : WithTop ℝ≥0)
      exact not_le.symm
    rw [eq]
    exact ((I.stop i).measurableSet_le_stopping_time (isStoppingTime_const F s)).compl

/-- The new first entry is the state *after* every endpoint input.
The original entries at the cut have already been included. -/
def restartList
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (s : ℝ≥0) {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F s] ξ)
    (I : Inserts F n) : Inserts F (n+1) where
  time := Fin.cons (fun _ => (s : WithTop ℝ≥0)) I.time
  stop := by
    intro i
    cases i using Fin.cases with
    | zero => exact isStoppingTime_const F s
    | succ j => exact I.stop j
  mass := Fin.cons ξ (afterInserts s I).mass
  known := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change Measurable[(isStoppingTime_const F s).measurableSpace] ξ
      rwa [IsStoppingTime.measurableSpace_const]
    | succ j => exact (afterInserts s I).known j

theorem after_inserts_at
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (s : ℝ≥0) (I : Inserts F n) (ω : Ω) (r : WithTop ℝ≥0) :
    impulseAt (afterInserts s I) ω r =
      if (s : WithTop ℝ≥0) < r then impulseAt I ω r else 0 := by
  by_cases h : (s : WithTop ℝ≥0) < r
  · rw [if_pos h]
    unfold impulseAt
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : r = I.time i ω
    · have he : (s : WithTop ℝ≥0) < I.time i ω := hi ▸ h
      simp only [afterInserts,if_pos hi,indicator_of_mem
        (show ω ∈ {w | (s : WithTop ℝ≥0) < I.time i w} from he)]
    simp [afterInserts,hi]
  rw [if_neg h]
  unfold impulseAt
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : r = I.time i ω
  · have he : ¬ (s : WithTop ℝ≥0) < I.time i ω := hi ▸ h
    simp only [afterInserts,if_pos hi,indicator_of_notMem
      (show ω ∉ {w | (s : WithTop ℝ≥0) < I.time i w} from he)]
  simp [afterInserts,hi]

theorem restart_list_at
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (s : ℝ≥0) {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F s] ξ)
    (I : Inserts F n) (ω : Ω) (r : WithTop ℝ≥0) :
    impulseAt (restartList s hξ I) ω r =
      (if r = (s : WithTop ℝ≥0) then ξ ω else 0) +
      (if (s : WithTop ℝ≥0) < r then impulseAt I ω r else 0) := by
  rw [← after_inserts_at s I ω r]
  simp only [impulseAt,restartList,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rfl

theorem restart_list_order
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {n l : ℕ} (s : ℝ≥0) {ξ ν : Ω → FiniteMeasure ℝ}
    (hξ : Measurable[F s] ξ) (hν : Measurable[F s] ν)
    {I : Inserts F n} {J : Inserts F l}
    (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure) (ho : OrderedImpulses P T I J) :
    OrderedImpulses P T (restartList s hξ I) (restartList s hν J) := by
  apply (ordered_impulses_iff T _ _).mpr
  filter_upwards [hi,(ordered_impulses_iff T I J).mp ho] with ω h hω r hr
  rw [restart_list_at,restart_list_at,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_add]
  apply add_le_add
  · split
    · exact h
    exact le_rfl
  split
  · exact hω r hr
  exact le_rfl

theorem restart_list_support
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {n : ℕ} (s : ℝ≥0) {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F s] ξ)
    (I : Inserts F n) {A : Set ℝ} (hx : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ A)
    (hsupp : ∀ᵐ ω ∂P, ∀ i, (s : WithTop ℝ≥0) < I.time i ω →
      I.time i ω ≤ (T : WithTop ℝ≥0) → ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ A) :
    ∀ᵐ ω ∂P, ∀ i, (restartList s hξ I).time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂((restartList s hξ I).mass i ω).toMeasure, x ∈ A := by
  filter_upwards [hx,hsupp] with ω h hw i
  cases i using Fin.cases with
  | zero =>
    intro _
    exact h
  | succ j =>
    intro hj
    by_cases he : (s : WithTop ℝ≥0) < I.time j ω
    · change ∀ᵐ x ∂((afterInserts s I).mass j ω).toMeasure, x ∈ A
      simpa only [afterInserts,indicator_of_mem
        (show ω ∈ {w | (s : WithTop ℝ≥0) < I.time j w} from he)] using hw j he hj
    change ∀ᵐ x ∂((afterInserts s I).mass j ω).toMeasure, x ∈ A
    dsimp only [afterInserts]
    rw [indicator_of_notMem (show ω ∉ {w | (s : WithTop ℝ≥0) < I.time j w} from he)]
    simp

end SHEUnified.R2
