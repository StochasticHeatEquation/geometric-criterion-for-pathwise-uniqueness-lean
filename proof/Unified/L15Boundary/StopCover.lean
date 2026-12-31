import DisjointProducts06

/-! Integral comparisons on a countable union of observations.
For a finite family, use each new event only off the earlier ones.
A stopping argument need not select a random time in a pointwise bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SHEUnified.PairFive.Stops
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s T : ℝ≥0} {A : Set Ω}
    {τ σ : Ω → WithTop ℝ≥0} {X M : ℝ≥0 → Ω → ℝ}


theorem observed_union {t : ℕ → ℝ≥0} {B : ℕ → Set Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P)
    (mb : ∀ i, MeasurableSet[F (t i)] (B i))
    (test : ∀ i D, MeasurableSet[F (t i)] D → D ⊆ B i →
      (∫ x in D, f x ∂P) ≤ ∫ x in D, g x ∂P) :
    (∫ x in ⋃ i, B i, f x ∂P) ≤ ∫ x in ⋃ i, B i, g x ∂P := by
  classical
  let U (I : Finset ℕ) := ⋃ i ∈ I, B i
  have finite (I : Finset ℕ) :
      (∫ x in U I, f x ∂P) ≤ ∫ x in U I, g x ∂P := by
    induction I using Finset.induction_on_max_value t with
    | empty => simp [U]
    | insert i I hi lt ih =>
      have em : MeasurableSet[F (t i)] (U I) :=
        MeasurableSet.biUnion (Set.to_countable _) (fun j hj => F.mono (lt j hj) _ (mb j))
      have eg : MeasurableSet (U I) := F.le (t i) _ em
      have eq : U (insert i I) = B i ∪ U I := by
        ext w
        simp only [U,mem_iUnion,Finset.mem_insert,mem_union]
        aesop
      have le : U I ⊆ U (insert i I) := eq ▸ subset_union_right
      have part : MeasurableSet[F (t i)] (U (insert i I) \ U I) := by
        rw [eq]
        exact ((mb i).union em).diff em
      have k := test i _ part (by rw [eq]; exact fun w h => h.1.resolve_right h.2)
      rw [setIntegral_sdiff eg hf.integrableOn le,setIntegral_sdiff eg hg.integrableOn le] at k
      linarith
  let V (n : ℕ) := U (Finset.range n)
  have eq : (⋃ n, V n) = ⋃ i, B i := by
    ext w
    simp only [V,U,mem_iUnion,Finset.mem_range]
    exact ⟨fun ⟨_,i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i+1,i,Nat.lt_succ_self _,h⟩⟩
  have mv : ∀ n, MeasurableSet (V n) := fun n =>
    MeasurableSet.biUnion (Set.to_countable _) (fun j _ => F.le _ _ (mb j))
  have mono : Monotone V := by
    intro a b le x hx
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,Finset.range_mono le hi,mem⟩
  rw [← eq]
  exact le_of_tendsto_of_tendsto (tendsto_setIntegral_of_monotone mv mono hf.integrableOn)
    (tendsto_setIntegral_of_monotone mv mono hg.integrableOn)
    (Eventually.of_forall fun n => finite (Finset.range n))

def gap (A : Set Ω) (T : ℝ≥0) (τ σ : Ω → WithTop ℝ≥0) : Set Ω :=
  {x | x ∈ A ∧ τ x < min (T : WithTop ℝ≥0) (σ x)}

def window (A : Set Ω) (s T : ℝ≥0) (τ σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) : Set Ω :=
  if t ∈ Icc s T then A ∩ {x | τ x < (t : WithTop ℝ≥0)} ∩ {x | (t : WithTop ℝ≥0) ≤ σ x}
  else ∅

theorem window_meas (ma : MeasurableSet[F s] A)
    (ht : IsStoppingTime F τ) (hu : IsStoppingTime F σ) (t : ℝ≥0) :
    MeasurableSet[F t] (window A s T τ σ t) := by
  unfold window
  split
  · rename_i h
    exact ((F.mono h.1 _ ma).inter (ht.measurableSet_lt t)).inter (hu.measurableSet_ge t)
  · exact @MeasurableSet.empty Ω (F t)

theorem gap_cover (start : ∀ x, (s : WithTop ℝ≥0) ≤ τ x) :
    gap A T τ σ = ⋃ i, window A s T τ σ (TopologicalSpace.denseSeq ℝ≥0 i) := by
  ext w
  constructor
  · rintro ⟨mem,lt⟩
    let b := min (T : WithTop ℝ≥0) (σ w)
    have be : b ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top T)).ne
    have ae : τ w ≠ ⊤ := (lt.trans_le le_top).ne
    have h : (τ w).untop ae < b.untop be := WithTop.coe_lt_coe.mp (by
      rw [WithTop.coe_untop,WithTop.coe_untop]; exact lt)
    have dens : Dense (range (TopologicalSpace.denseSeq ℝ≥0)) :=
      TopologicalSpace.denseRange_denseSeq ℝ≥0
    obtain ⟨_,⟨i,rfl⟩,l,r⟩ := dens.exists_between h
    have L := WithTop.coe_lt_coe.mpr l
    have R := WithTop.coe_lt_coe.mpr r
    rw [WithTop.coe_untop] at L R
    have inside : TopologicalSpace.denseSeq ℝ≥0 i ∈ Icc s T :=
      ⟨WithTop.coe_le_coe.mp ((start w).trans L.le),
       WithTop.coe_le_coe.mp (R.le.trans (min_le_left ..))⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    rw [window,ite_eq_left inside]
    exact ⟨⟨mem,L⟩,R.le.trans (min_le_right ..)⟩
  · intro h
    obtain ⟨i,mem⟩ := mem_iUnion.mp h
    rw [window] at mem
    split at mem
    · rename_i h
      exact ⟨mem.1.1,mem.1.2.trans_le (le_min (WithTop.coe_le_coe.mpr h.2) mem.2)⟩
    · exact False.elim mem

theorem gap_meas (ma : MeasurableSet[F s] A)
    (ht : IsStoppingTime F τ) (hu : IsStoppingTime F σ)
    (start : ∀ x, (s : WithTop ℝ≥0) ≤ τ x) : MeasurableSet (gap A T τ σ) := by
  rw [gap_cover start]
  exact MeasurableSet.iUnion fun i => F.le _ _ (window_meas ma ht hu _)

end SHEUnified.PairFive.Stops
