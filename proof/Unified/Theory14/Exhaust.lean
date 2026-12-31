import Unified.Theory14.Code
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

open MeasureTheory MeasurableSpace Set Filter Classical
open scoped ENNReal
noncomputable section
namespace Unified.Theory14.Exhaust

variable {M : Type} [m : MeasurableSpace M] (η : Measure M)

theorem basis [SigmaFinite η] [CountablyGenerated M] [SeparatesPoints M] :
    ∃ f : ℕ → Set M, (∀ i, MeasurableSet (f i)) ∧
      (∀ a, ∃ i, a ∈ f i ∧ η (f i) ≠ ∞) ∧
      (∀ a b, a ≠ b → ∃ i, ¬(a ∈ f i ↔ b ∈ f i)) := by
  let S := countableGeneratingSet M ∪ range (spanningSets η)
  have hc : S.Countable := countable_countableGeneratingSet.union (countable_range _)
  have he : ∅ ∈ S := Or.inl empty_mem_countableGeneratingSet
  let f := enumerateCountable hc ∅
  have hf : range f = S := range_enumerateCountable_of_mem hc he
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    have h : f i ∈ S := hf ▸ mem_range_self i
    rcases h with h | ⟨n,hn⟩
    · exact measurableSet_countableGeneratingSet h
    · rw [← hn]
      exact measurableSet_spanningSets η n
  · intro a
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show a ∈ ⋃ n, spanningSets η n by simp)
    obtain ⟨i,hi⟩ := show spanningSets η n ∈ range f by rw [hf]; exact Or.inr (mem_range_self _)
    exact ⟨i,hi.symm ▸ hn, by rw [hi]; exact (measure_spanningSets_lt_top η n).ne⟩
  · intro a b hab
    have : @SeparatesPoints M (generateFrom (countableGeneratingSet M)) := by
      rw [generateFrom_countableGeneratingSet]
      infer_instance
    by_contra! h
    apply hab
    apply separating_of_generateFrom (countableGeneratingSet M)
    intro s hs
    obtain ⟨i,rfl⟩ := show s ∈ range f by rw [hf]; exact Or.inl hs
    exact h i

variable (f : ℕ → Set M)

omit m in
theorem shrink (a : M) {r t : ℕ} (h : r ≤ t) :
    memPartitionSet f t a ⊆ memPartitionSet f r a := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih =>
    rw [memPartitionSet_succ]
    split
    · exact inter_subset_left.trans ih
    · exact sdiff_subset.trans ih

omit m in
theorem same {n i : ℕ} (h : i < n) {a b : M} (hb : b ∈ memPartitionSet f n a) :
    a ∈ f i ↔ b ∈ f i := by
  have e := shrink f a (show i+1 ≤ n from h) hb
  rw [memPartitionSet_succ] at e
  split at e
  · exact iff_of_true (by assumption) e.2
  · exact iff_of_false (by assumption) e.2

def core : Set M := {a | ∀ n, η (memPartitionSet f n a) ≠ 0}

theorem core_full : ∀ᵐ a ∂η, a ∈ core η f := by
  apply ae_all_iff.mpr
  intro n
  have good (s : memPartition f n) : ∀ᵐ a ∂η, a ∈ s.val → η s.val ≠ 0 := by
    by_cases h : η s.val = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with a ha using fun h' => (ha h').elim
    · exact ae_of_all _ fun _ _ => h
  filter_upwards [ae_all_iff.mpr good] with a h
  exact h ⟨_,memPartitionSet_mem f n a⟩ (mem_memPartitionSet f n a)

theorem core_meas (mf : ∀ n, MeasurableSet (f n)) : MeasurableSet (core η f) := by
  have eq : core η f = ⋂ n, ⋃ s : memPartition f n, if η s.val ≠ 0 then s.val else ∅ := by
    ext a
    simp only [core, mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h n
      refine ⟨⟨_,memPartitionSet_mem f n a⟩,?_⟩
      rw [ite_eq_left (h n)]
      exact mem_memPartitionSet f n a
    · intro h n
      obtain ⟨s,hs⟩ := h n
      split at hs
      · rwa [memPartitionSet_of_mem s.property hs]
      · exact (notMem_empty a hs).elim
  rw [eq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s => by
    split
    · exact measurableSet_memPartition mf n s.property
    · exact MeasurableSet.empty

end Unified.Theory14.Exhaust
