import SHEUnified.R2.ImpulseExcess
import SHEUnified.R2.StableSources

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10
open Classical

/-- Suppress the entire batch at the stopping time and all later
insertions. Each suppression decision is made at the original input time. -/
def strictPastInserts
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (I : Inserts F n) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    Inserts F n where
  time := I.time
  stop := I.stop
  mass i := {ω | I.time i ω < τ ω}.indicator (I.mass i)
  known i := by
    have he : MeasurableSet[(I.stop i).measurableSpace] {ω | I.time i ω < τ ω} := by
      have eq : {ω | I.time i ω < τ ω} = {ω | τ ω ≤ I.time i ω}ᶜ := by
        ext ω
        simp
      rw [eq]
      exact (hτ.measurableSet_stopping_time_le (I.stop i)).compl
    exact (I.known i).indicator he

theorem strict_past_support
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {n : ℕ} {T : ℝ≥0} {A : Set ℝ} (I : Inserts F n)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (h : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ A) :
    ∀ᵐ ω ∂P, ∀ i, (strictPastInserts I hτ).time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂((strictPastInserts I hτ).mass i ω).toMeasure, x ∈ A := by
  filter_upwards [h] with ω hw i hi
  by_cases he : I.time i ω < τ ω
  · simpa only [strictPastInserts,indicator_of_mem (show ω ∈ {x | I.time i x < τ x} from he)]
      using hw i hi
  simp [strictPastInserts,he]

theorem strict_past_mass
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (I : Inserts F n) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (ω : Ω) (r : WithTop ℝ≥0) :
    impulseAt (strictPastInserts I hτ) ω r = if r < τ ω then impulseAt I ω r else 0 := by
  by_cases ht : r < τ ω
  · rw [if_pos ht]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : r = I.time i ω
    · have he : I.time i ω < τ ω := hi ▸ ht
      simp [strictPastInserts,hi,he]
    simp [strictPastInserts,hi]
  rw [if_neg ht]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : r = I.time i ω
  · have he : ¬ I.time i ω < τ ω := hi ▸ ht
    simp [strictPastInserts,hi,he]
  simp [strictPastInserts,hi]

theorem strict_past_order
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {n l : ℕ} {T : ℝ≥0} {I : Inserts F n} {J : Inserts F l}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) (ho : OrderedImpulses P T I J) :
    OrderedImpulses P T (strictPastInserts I hτ) (strictPastInserts J hτ) := by
  apply (ordered_impulses_iff T _ _).mpr
  filter_upwards [(ordered_impulses_iff T I J).mp ho] with ω hw r hr
  rw [strict_past_mass,strict_past_mass]
  split
  · exact hw r hr
  exact le_rfl

theorem strict_past_input
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} {T : ℝ≥0} (A : Option (ℝ × ℝ)) (ξ : Ω → FiniteMeasure ℝ)
    (I : Inserts F n) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (ω : Ω) (p : ℝ × ℝ) (hp : (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω) :
    givenField (T := T) A ξ (.inserted .empty I) ω p =
      givenField (T := T) A ξ (.inserted .empty (strictPastInserts I hτ)) ω p := by
  simp only [givenField,beforeInput]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [strictPastInserts]
  refine ite_congr rfl (fun hi ↦ ?_) (fun _ ↦ rfl)
  rw [indicator_of_mem (show ω ∈ {w | I.time i w < τ w} from hi.trans_le hp)]

end SHEUnified.R2
