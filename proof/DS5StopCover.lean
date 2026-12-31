import DS5CutBudget

/-! A countable first-detection argument, with the finite-grid induction
    used in Group01Cross.conditional_half_grid. The integrand here is
    integrable, with its integral controlled on every observable subevent
    of a reading. No assumption on how often the readings occur. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable SheTheorem
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Cut
set_option maxHeartbeats 2200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h : ℝ}
    {p : Trial P F q H a K A h}

theorem stop_cover {f : Ω → ℝ} (hi : Integrable f P) (t₀ : ℝ≥0)
    (E : ℝ≥0 → Set Ω)
    (em : ∀ t ∈ Icc t₀ 2, MeasurableSet[F t] (E t))
    (step : ∀ t ∈ Icc t₀ 2, ∀ B, MeasurableSet[F t] B → B ⊆ E t → (∫ w in B, f w ∂P) ≤ 0)
    {A₀ : Set Ω} (ma : MeasurableSet A₀)
    (inside : ∀ t ∈ Icc t₀ 2, E t ⊆ A₀)
    (hits : ∀ᵐ w ∂P, w ∈ A₀ → 0 < f w →
      ∃ n, denseSeq ℝ≥0 n ∈ Icc t₀ 2 ∧ w ∈ E (denseSeq ℝ≥0 n)) :
    (∫ w in A₀, f w ∂P) ≤ 0 := by
  classical
  let d := denseSeq ℝ≥0
  let s := fun n => ((Finset.range n).image d).filter (· ∈ Icc t₀ 2)
  let G := fun (r : Finset ℝ≥0) => ⋃ t ∈ r, E t
  let U := ⋃ n, G (s n)
  have hs : Monotone s := fun _ _ h => Finset.filter_subset_filter _
    (Finset.image_mono d (Finset.range_mono h))
  have ht (n) (t) (h : t ∈ s n) : t ∈ Icc t₀ 2 := (Finset.mem_filter.mp h).2
  have gm (n) : MeasurableSet (G (s n)) :=
    Finset.measurableSet_biUnion (s n) fun t h => F.le t _ (em _ (ht n t h))
  have mono : Monotone (fun n => G (s n)) := by
    intro i j hij w hw
    obtain ⟨t,hx,he⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨t,hs hij hx,he⟩
  have finite (r : Finset ℝ≥0) (h : ∀ t ∈ r, t ∈ Icc t₀ 2) :
      (∫ w in G r, f w ∂P) ≤ 0 := by
    induction r using Finset.induction_on_max with
    | empty => simp [G]
    | insert t r lt ih =>
      have hr : ∀ i ∈ r, i ∈ Icc t₀ 2 := fun i m => h i (Finset.mem_insert_of_mem m)
      have tt := h t (Finset.mem_insert_self ..)
      have hg : MeasurableSet[F t] (G r) :=
        Finset.measurableSet_biUnion r fun i m => F.mono (lt i m).le _ (em i (hr i m))
      let B := E t \ G r
      have mb : MeasurableSet[F t] B := (em t tt).diff hg
      have hb := step t tt B mb (fun _ hw => hw.1)
      have dis : Disjoint (G r) B := disjoint_left.mpr fun _ x y => y.2 x
      have eq : G (insert t r) = G r ∪ B := by
        ext w
        constructor
        · intro hw
          by_cases he : w ∈ G r
          · exact Or.inl he
          obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hw
          rcases Finset.mem_insert.mp hi with rfl|hm
          · exact Or.inr ⟨hx,he⟩
          · exact (he (mem_iUnion₂.mpr ⟨i,hm,hx⟩)).elim
        · rintro (h1|h2)
          · obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp h1
            exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_of_mem hi,hx⟩
          · exact mem_iUnion₂.mpr ⟨t,Finset.mem_insert_self ..,h2.1⟩
      rw [eq,setIntegral_union dis (F.le _ _ mb) hi.integrableOn hi.integrableOn]
      exact add_nonpos (ih hr) hb
  have lim : (∫ w in U, f w ∂P) ≤ 0 :=
    le_of_tendsto' (tendsto_setIntegral_of_monotone gm mono hi.integrableOn)
      (fun n => finite _ (ht n))
  have um : MeasurableSet U := MeasurableSet.iUnion gm
  rw [← integral_indicator ma]
  rw [← integral_indicator um] at lim
  refine le_trans (integral_mono_ae (hi.indicator ma) (hi.indicator um) ?_) lim
  filter_upwards [hits] with w hw
  by_cases hu : w ∈ U
  · obtain ⟨n,hn⟩ := mem_iUnion.mp hu
    obtain ⟨t,ht',he⟩ := mem_iUnion₂.mp hn
    rw [indicator_of_mem hu,indicator_of_mem (inside t (ht n t ht') he)]
  rw [indicator_of_notMem hu]
  by_cases ha : w ∈ A₀
  · rw [indicator_of_mem ha]
    by_contra! hp
    obtain ⟨n,hd,he⟩ := hw ha hp
    exact hu (mem_iUnion.mpr ⟨n+1,mem_iUnion₂.mpr ⟨d n,Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self n)),hd⟩,he⟩⟩)
  · rw [indicator_of_notMem ha]

#print axioms stop_cover
end DS5.Cut
