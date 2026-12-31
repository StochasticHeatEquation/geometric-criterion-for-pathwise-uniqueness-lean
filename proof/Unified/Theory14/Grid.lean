import Unified.Theory14.Exhaust

open MeasureTheory MeasurableSpace Set Filter Classical
open scoped ENNReal
noncomputable section
namespace Unified.Theory14.Exhaust

variable {M : Type} [m : MeasurableSpace M] (η : Measure M) (f : ℕ → Set M)

def live (n : ℕ) : Set (Set M) := {s | s ∈ memPartition f n ∧ η s ≠ 0 ∧ η s ≠ ∞}

instance live_fintype (n : ℕ) : Fintype (live η f n) :=
  ((finite_memPartition f n).subset (show live η f n ⊆ memPartition f n from fun _ h => h.1)).fintype

abbrev dim (n : ℕ) := Fintype.card (live η f n)
def index (n : ℕ) : Fin (dim η f n) ≃ live η f n := (Fintype.equivFin _).symm
def box (n : ℕ) (i : Fin (dim η f n)) : Set M := (index η f n i).val

theorem locate (n : ℕ) (a : core η f) (h : η (memPartitionSet f n a.val) ≠ ∞) :
    ∃ i, box η f n i = memPartitionSet f n a.val := by
  obtain ⟨i,hi⟩ := (index η f n).surjective
    ⟨_,memPartitionSet_mem f n a.val,a.property n,h⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem mass (mf : ∀ n, MeasurableSet (f n)) (s : Set M) :
    (η.comap (Subtype.val : core η f → M)) (Subtype.val ⁻¹' s) = η s := by
  rw [comap_subtypeVal_apply (core_meas η f mf), image_preimage_eq_inter_range,
    Subtype.range_val]
  apply measure_congr
  filter_upwards [core_full η f] with a ha
  exact and_iff_left ha

def grid (mf : ∀ n, MeasurableSet (f n)) (cover : ∀ a, ∃ i, a ∈ f i ∧ η (f i) ≠ ∞)
    (sep : ∀ a b, a ≠ b → ∃ i, ¬(a ∈ f i ↔ b ∈ f i)) :
    Grid (core η f) (η.comap Subtype.val) where
  dim := dim η f
  cell n i := Subtype.val ⁻¹' box η f n i
  meas n i := measurable_subtypeVal (measurableSet_memPartition mf n (index η f n i).property.1)
  disj n := by
    intro i j hij
    have hd := disjoint_memPartition f n (index η f n i).property.1
      (index η f n j).property.1 (fun h => hij ((index η f n).injective (Subtype.ext h)))
    exact hd.preimage _
  pos n i := by
    rw [mass η f mf]
    exact (index η f n i).property.2.1
  finite n i := by
    rw [mass η f mf]
    exact (index η f n i).property.2.2
  cover a := by
    obtain ⟨i,hi,hfin⟩ := cover a.val
    have hs : memPartitionSet f (i+1) a.val ⊆ f i :=
      fun _ hb => (same f (Nat.lt_succ_self i) hb).mp hi
    obtain ⟨j,hj⟩ := locate η f (i+1) a ((measure_mono hs).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
    exact ⟨i+1,j,show a.val ∈ box η f (i+1) j by rw [hj]; exact mem_memPartitionSet _ _ _⟩
  distinguish a b hab := by
    obtain ⟨i,hi⟩ := sep a.val b.val (fun h => hab (Subtype.ext h))
    filter_upwards [eventually_gt_atTop i] with n hn
    intro j ha hb
    have eq := memPartitionSet_of_mem (index η f n j).property.1 (show a.val ∈ box η f n j from ha)
    apply hi
    apply same f hn
    rw [eq]
    exact hb
  children h i := Finset.univ.filter (fun j => box η f _ j ⊆ box η f _ i)
  partition := by
    intro r t h i
    ext a
    change a.val ∈ box η f r i ↔ a ∈ ⋃ j ∈ Finset.univ.filter
      (fun j => box η f t j ⊆ box η f r i), (Subtype.val ⁻¹' box η f t j : Set (core η f))
    constructor
    · intro ha
      have eq : memPartitionSet f r a.val = box η f r i :=
        memPartitionSet_of_mem (index η f r i).property.1 ha
      have hs := shrink f a.val h
      rw [eq] at hs
      obtain ⟨j,hj⟩ := locate η f t a
        ((measure_mono hs).trans_lt (lt_top_iff_ne_top.mpr (index η f r i).property.2.2)).ne
      refine mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · rwa [hj]
      · rw [hj]
        exact mem_memPartitionSet _ _ _
    · intro ha
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp ha
      exact (Finset.mem_filter.mp hj).2 hx

/-- A sigma-finite countably generated separating mark space admits the
required finite positive cells after removal of one measurable null set. -/
theorem exists_grid [SigmaFinite η] [CountablyGenerated M] [SeparatesPoints M] :
    ∃ A : Set M, MeasurableSet A ∧ (∀ᵐ a ∂η, a ∈ A) ∧
      Nonempty (Grid A (η.comap Subtype.val)) := by
  obtain ⟨g,mg,hc,hs⟩ := basis η
  exact ⟨core η g,core_meas η g mg,core_full η g,⟨grid η g mg hc hs⟩⟩

#print axioms exists_grid
end Unified.Theory14.Exhaust
