import Unified.Theory10.BandSource
import Mathlib.MeasureTheory.Measure.AddContent.CompactSystem

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open TopologicalSpace Unified.Gaussian

/-- The cores lie in the original countable algebra. Their compact
closures need not lie in that algebra. -/
def cores (s : Set ℝ) := {t | t ∈ ringSets ∧ IsCompact (closure t) ∧ closure t ⊆ s}

def HasCores (s : Set ℝ) := ∀ x ∈ s, ∃ t ∈ cores s, x ∈ t

variable {s t : Set ℝ}

theorem open_cores (hs : IsOpen s) : HasCores s := by
  intro x hx
  obtain ⟨k,hk,hxk,hks⟩ := exists_compact_subset hs hx
  obtain ⟨u,hu,hxu,huk⟩ := (isBasis_countableBasis ℝ).isOpen_iff.mp
    isOpen_interior x hxk
  have he := closure_minimal (huk.trans interior_subset) hk.isClosed
  exact ⟨u,⟨self_subset_generateSetAlgebra hu,hk.of_isClosed_subset isClosed_closure he,
    he.trans hks⟩,hxu⟩

theorem closed_cores (hs : IsClosed s) (hr : s ∈ ringSets) : HasCores s := by
  intro x hx
  obtain ⟨u,⟨hu,hk,_⟩,hxu⟩ := open_cores isOpen_univ x (mem_univ _)
  exact ⟨u ∩ s,⟨ring_alg.inter_mem hu hr,
    hk.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left),
    closure_minimal inter_subset_right hs⟩,hxu,hx⟩

theorem HasCores.union (hs : HasCores s) (ht : HasCores t) : HasCores (s ∪ t) := by
  rintro x (hx|hx)
  · obtain ⟨u,⟨hu,hk,hc⟩,he⟩ := hs x hx
    exact ⟨u,⟨hu,hk,hc.trans subset_union_left⟩,he⟩
  obtain ⟨u,⟨hu,hk,hc⟩,he⟩ := ht x hx
  exact ⟨u,⟨hu,hk,hc.trans subset_union_right⟩,he⟩

theorem HasCores.inter (hs : HasCores s) (ht : HasCores t) : HasCores (s ∩ t) := by
  intro x hx
  obtain ⟨u,⟨hu,hk,hc⟩,he⟩ := hs x hx.1
  obtain ⟨v,⟨hv,_,hd⟩,hf⟩ := ht x hx.2
  exact ⟨u ∩ v,⟨ring_alg.inter_mem hu hv,
    hk.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left),
    closure_inter_subset.trans (inter_subset_inter hc hd)⟩,he,hf⟩

theorem ring_cores (hs : s ∈ ringSets) : HasCores s ∧ HasCores sᶜ := by
  unfold ringSets at hs
  induction hs using generateSetAlgebra_induction with
  | base u h =>
    have ho := isOpen_of_mem_countableBasis h
    exact ⟨open_cores ho,closed_cores ho.isClosed_compl
      (ring_alg.compl_mem (self_subset_generateSetAlgebra h))⟩
  | empty => exact ⟨open_cores isOpen_empty,open_cores isClosed_empty.isOpen_compl⟩
  | compl u _ ih => exact ⟨ih.2,by simpa only [compl_compl] using ih.1⟩
  | union u v _ _ ih jh =>
    rw [compl_union]
    exact ⟨ih.1.union jh.1,ih.2.inter jh.2⟩

theorem core_cover (hs : s ∈ ringSets) :
    ∃ k : ℕ → Set ℝ, (∀ n, k n ∈ cores s) ∧ Monotone k ∧ ⋃ n, k n = s := by
  have he : ∅ ∈ cores s := ⟨ring_alg.empty_mem,by simp,by simp⟩
  have hc : (cores s).Countable := ring_count.mono fun _ h => h.1
  obtain ⟨f,hf⟩ := hc.exists_eq_range ⟨∅,he⟩
  have hmem (i : ℕ) : f i ∈ cores s := hf.symm ▸ mem_range_self i
  let k (n : ℕ) := ⋃ i ∈ Finset.range n, f i
  have hcore (n : ℕ) : k n ∈ cores s := by
    induction n with
    | zero => simpa [k] using he
    | succ n ih =>
      have e : k (n+1) = f n ∪ k n := by
        unfold k
        rw [Finset.range_add_one]
        change (⋃ i ∈ (↑(insert n (Finset.range n)) : Set ℕ), f i) = _
        rw [Finset.coe_insert,Set.biUnion_insert]
        rfl
      rw [e]
      refine ⟨ring_alg.union_mem (hmem n).1 ih.1,?_,?_⟩
      · rw [closure_union]; exact (hmem n).2.1.union ih.2.1
      rw [closure_union]; exact union_subset (hmem n).2.2 ih.2.2
  refine ⟨k,hcore,?_,Subset.antisymm (iUnion_subset fun n =>
    subset_closure.trans (hcore n).2.2) ?_⟩
  · exact fun _ _ h => iUnion₂_mono' fun i hi =>
      ⟨i,Finset.range_mono h hi,Subset.rfl⟩
  intro x hx
  obtain ⟨t,ht,hxt⟩ := (ring_cores hs).1 x hx
  rw [hf] at ht
  obtain ⟨i,rfl⟩ := ht
  exact mem_iUnion.mpr ⟨i+1,mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self _),hxt⟩⟩

end Unified.Theory10
