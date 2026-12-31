import SHEUnified.R2.ExcessMeasure
import SHEUnified.R2.CoincidentInserts

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10
open Classical

/-- Compare total impulses at the union of the times on the horizon.
No ordering of the two lists or choice of a deterministic pairing. -/
def OrderedImpulses
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n l : ℕ}
    (P : Measure Ω) (T : ℝ≥0) (I : Inserts F n) (J : Inserts F l) : Prop :=
  ∀ᵐ ω ∂P, ∀ r : WithTop ℝ≥0, r ≤ (T : WithTop ℝ≥0) →
    ((∃ i, r = I.time i ω) ∨ ∃ j, r = J.time j ω) →
    (impulseAt I ω r).toMeasure ≤ (impulseAt J ω r).toMeasure

def residualInserts
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n l : ℕ}
    (I : Inserts F n) (J : Inserts F l) : Inserts F l :=
  aggregateOn J (fun ω t => measure_excess (impulseAt I ω t) (impulseAt J ω t))
    (fun j => @measurable_excess Ω (J.stop j).measurableSpace _ _
      (impulse_at_known I (J.stop j)) (impulse_at_known J (J.stop j)))

theorem ordered_impulses_iff
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m} {n l : ℕ}
    (T : ℝ≥0) (I : Inserts F n) (J : Inserts F l) :
    OrderedImpulses P T I J ↔
      ∀ᵐ ω ∂P, ∀ r : WithTop ℝ≥0, r ≤ (T : WithTop ℝ≥0) →
        (impulseAt I ω r).toMeasure ≤ (impulseAt J ω r).toMeasure := by
  constructor
  · intro h
    filter_upwards [h] with ω hw r hr
    by_cases hi : ∃ i, r = I.time i ω
    · exact hw r hr (Or.inl hi)
    rw [impulse_at_absent I hi]
    exact bot_le
  intro h
  exact h.mono fun _ hw r hr _ => hw r hr

theorem residual_impulses
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {n l : ℕ} {T : ℝ≥0} {I : Inserts F n} {J : Inserts F l}
    (ho : OrderedImpulses P T I J) :
    (residualInserts I J).time = J.time ∧
    ∀ᵐ ω ∂P, ∀ r : WithTop ℝ≥0, r ≤ (T : WithTop ℝ≥0) →
      impulseAt J ω r = impulseAt I ω r + impulseAt (residualInserts I J) ω r := by
  refine ⟨rfl,?_⟩
  filter_upwards [(ordered_impulses_iff T I J).mp ho] with ω hw r hr
  unfold residualInserts
  rw [aggregate_at]
  split
  · exact Subtype.ext (excess_decomposition (hw r hr))
  next h =>
    have hz := impulse_at_absent J h
    have h1 := hw r hr
    rw [hz] at h1
    rw [hz,add_zero]
    exact Subtype.ext (le_antisymm bot_le h1)

/-- Sum an arbitrary additive reading by actual times, allowing an
enlarged index set of times. This also includes the empty list. -/
theorem group_impulse_read
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) (ω : Ω) (f : WithTop ℝ≥0 → FiniteMeasure ℝ →+ ℝ)
    (s : Finset (WithTop ℝ≥0)) (hs : ∀ i, I.time i ω ∈ s) :
    (∑ i, f (I.time i ω) (I.mass i ω)) = ∑ r ∈ s, f r (impulseAt I ω r) := by
  simp only [impulseAt,map_sum]
  rw [Finset.sum_comm (s := s)]
  symm
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_eq_single_of_mem (I.time i ω) (hs i)]
  · simp
  intro r _ hr
  simp [hr]

theorem split_impulse_read
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {n l : ℕ} {T : ℝ≥0} {I : Inserts F n} {J : Inserts F l}
    (ho : OrderedImpulses P T I J) :
    ∀ᵐ ω ∂P, ∀ f : WithTop ℝ≥0 → FiniteMeasure ℝ →+ ℝ,
      (∀ r, (T : WithTop ℝ≥0) < r → ∀ μ, f r μ = 0) →
      (∑ j, f (J.time j ω) (J.mass j ω)) =
        (∑ i, f (I.time i ω) (I.mass i ω)) +
        ∑ j, f (J.time j ω) ((residualInserts I J).mass j ω) := by
  filter_upwards [(residual_impulses ho).2] with ω hw f hf
  let s := Finset.univ.image (fun i => I.time i ω) ∪ Finset.univ.image (fun j => J.time j ω)
  have hi (i) : I.time i ω ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hj (j) : J.time j ω ∈ s := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let K := residualInserts I J
  change _ = _ + ∑ j, f (K.time j ω) (K.mass j ω)
  rw [group_impulse_read J ω f s hj,group_impulse_read I ω f s hi,
    group_impulse_read K ω f s hj,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro r _
  rcases le_or_gt r (T : WithTop ℝ≥0) with hr|hr
  · rw [hw r hr,map_add]
  rw [hf r hr,hf r hr,hf r hr,add_zero]

end SHEUnified.R2
