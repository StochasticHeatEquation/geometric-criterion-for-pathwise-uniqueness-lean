import Unified.Theory14.Actual
import Unified.Theory14.Time16
import Unified.PoissonJump

open MeasureTheory ProbabilityTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14

variable {M Ω : Type} [MeasurableSpace M] [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {F : Filtration ℝ≥0 m}

/-- Pull back the actual atoms along the mark embedding. -/
def atoms (e : M → Point) (μ : Measure Point) := {x | μ {e x} ≠ 0}

theorem time_inj (D : MarkedPRM a P F) {e : M → Point} (he : MeasurableEmbedding e) :
    ∀ᵐ ω ∂P, InjOn (fun x => ((e x).1 : ℝ)) (atoms e (D.N ω)) := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [Time16.time_simple D,D.all_atoms_ge_one,hz] with ω hs hu h0
  intro x hx y hy hxy
  have ht : (e x).1 = (e y).1 := NNReal.coe_injective hxy
  have hpos : 0 < (e x).1 := pos_of_ne_zero fun h =>
    hx (measure_mono_null (singleton_subset_iff.mpr h) h0)
  by_contra hne
  have hdis : Disjoint ({e x} : Set Point) {e y} :=
    disjoint_singleton.mpr (he.injective.ne hne)
  have hsub : ({e x} : Set Point) ∪ {e y} ⊆ {q | q.1 = (e x).1} :=
    union_subset (singleton_subset_iff.mpr rfl) (singleton_subset_iff.mpr ht.symm)
  have h : (1 : ℝ≥0∞) + 1 ≤ 1 := by
    apply (add_le_add (hu _ hx) (hu _ hy)).trans
    rw [← measure_union hdis (measurableSet_singleton _)]
    exact (measure_mono hsub).trans (hs _ hpos)
  norm_num at h

theorem finite_atoms {μ : Measure Point} (hu : ∀ p, μ {p} ≠ 0 → 1 ≤ μ {p})
    {e : M → Point} (he : MeasurableEmbedding e) (A : Set M) (k : ℕ)
    (hc : μ (e '' A) = k) : (atoms e μ ∩ A).Finite := by
  classical
  by_contra inf
  obtain ⟨s,hs,hfin,hcard⟩ := Set.Infinite.exists_subset_ncard_eq inf (k+1)
  have hd : PairwiseDisjoint (↑hfin.toFinset) (fun x => ({e x} : Set Point)) :=
    fun _ _ _ _ h => disjoint_singleton.mpr (he.injective.ne h)
  have hle : (↑hfin.toFinset.card : ℝ≥0∞) ≤ k := by
    calc
      _ = ∑ _x ∈ hfin.toFinset, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ x ∈ hfin.toFinset, μ {e x} := Finset.sum_le_sum fun x hx =>
        hu _ (hs (hfin.mem_toFinset.mp hx)).1
      _ ≤ k := by
        rw [← measure_biUnion_finset hd (fun _ _ => measurableSet_singleton _), ← hc]
        apply measure_mono
        refine iUnion₂_subset fun x hx => singleton_subset_iff.mpr ?_
        exact mem_image_of_mem e (hs (hfin.mem_toFinset.mp hx)).2
  have h : hfin.toFinset.card ≤ k := by exact_mod_cast hle
  rw [← Set.ncard_eq_toFinset_card s hfin,hcard] at h
  omega

omit [MeasurableSpace M] in
theorem cell_support {μ : Measure Point} (ha : ∀ᵐ p ∂μ, μ {p} ≠ 0)
    {e : M → Point} (A : Set M) (k : ℕ) (hc : μ (e '' A) = k) :
    0 < k ↔ ∃ x ∈ atoms e μ, x ∈ A := by
  constructor
  · intro hk
    by_contra bad
    have hn : μ (e '' A) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ha] with p hp
      rintro ⟨x,hx,rfl⟩
      exact bad ⟨x,hp,hx⟩
    rw [hc] at hn
    exact hk.ne' (by exact_mod_cast hn)
  · rintro ⟨x,hx,hA⟩
    apply Nat.pos_of_ne_zero
    intro hz
    apply hx
    exact measure_mono_null (singleton_subset_iff.mpr (mem_image_of_mem e hA))
      (by rw [hc,hz,Nat.cast_zero])

/-- All cells and all input times on a single event, before chain selection. -/
theorem driver_support (D : MarkedPRM a P F) {e : M → Point} (he : MeasurableEmbedding e)
    (E : Grid M ((intensity a).comap e)) (Z : Ω → E.Code)
    (rep : ∀ᵐ ω ∂P, ∀ t j, D.N ω (e '' E.cell t j) = ((Z ω).val t j : ℝ≥0∞)) :
    ∀ᵐ ω ∂P, InjOn (fun x => ((e x).1 : ℝ)) (atoms e (D.N ω)) ∧
      (∀ t j, (atoms e (D.N ω) ∩ E.cell t j).Finite) ∧
      ∀ t j, 0 < (Z ω).val t j ↔ ∃ x ∈ atoms e (D.N ω), x ∈ E.cell t j := by
  filter_upwards [time_inj D he,D.all_atoms_ge_one,D.atomic_support,rep] with ω ht hu ha hr
  exact ⟨ht,fun t j => finite_atoms hu he _ _ (hr t j),
    fun t j => cell_support ha _ _ (hr t j)⟩

#print axioms time_inj
#print axioms finite_atoms
#print axioms cell_support
#print axioms driver_support
end Unified.Theory14
