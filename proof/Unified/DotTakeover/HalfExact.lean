import Mathlib
open MeasureTheory Filter Set Topology
open scoped NNReal
namespace Group01Cross
-- Reuse the Group02 finite-grid core in isolation.
set_option maxHeartbeats 1000000

theorem conditional_half_grid {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {M Y : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hY : Supermartingale Y ℱ P)
    (u : ℝ≥0) (hdom : Y u ≤ᵐ[P] M u)
    (B : Set Ω) (s : ℕ → Finset ℝ≥0) (hs : Monotone s)
    (hu : ∀ n, ∀ t ∈ s n, t ≤ u)
    (hB : B = ⋃ n, ⋃ t ∈ s n, {ω | Y t ω < M t ω / 2}) :
    P[B.indicator (M u) | ℱ 0] ≤ᵐ[P] fun ω => 2 * P[M u - Y u | ℱ 0] ω := by
  classical
  let E := fun t => {ω | Y t ω < M t ω / 2}
  let G := fun (r : Finset ℝ≥0) => ⋃ t ∈ r, E t
  have em (t) : MeasurableSet[ℱ t] (E t) :=
    measurableSet_lt (hY.stronglyAdapted t).measurable
      ((hM.stronglyAdapted t).measurable.div_const 2)
  have gm (r) : MeasurableSet (G r) :=
    Finset.measurableSet_biUnion r fun t _ => ℱ.le t _ (em t)
  have bm : MeasurableSet B := by
    rw [hB]
    exact MeasurableSet.iUnion fun n => gm (s n)
  have hd := (hM.integrable u).sub (hY.integrable u)
  have hi := (hM.integrable u).indicator bm
  refine ae_le_of_ae_le_trim (hm := ℱ.le 0) ?_
  refine ae_le_of_forall_setIntegral_le
    (Integrable.trim _ integrable_condExp stronglyMeasurable_condExp)
    (Integrable.trim _ (integrable_condExp.const_mul 2)
      (stronglyMeasurable_condExp.const_mul 2)) ?_
  intro A hA _
  rw [← setIntegral_trim (ℱ.le 0) stronglyMeasurable_condExp hA,
    ← setIntegral_trim (ℱ.le 0) (stronglyMeasurable_condExp.const_mul 2) hA,
    integral_const_mul, setIntegral_condExp (ℱ.le 0) hi hA,
    setIntegral_condExp (ℱ.le 0) hd hA, setIntegral_indicator bm]
  have step (r : Finset ℝ≥0) (hr : ∀ t ∈ r, t ≤ u) :
      2 * (∫ ω in A ∩ G r, Y u ω ∂P) ≤ ∫ ω in A ∩ G r, M u ω ∂P := by
    induction r using Finset.induction_on_max with
    | empty => simp [G]
    | insert t r lt ih =>
      have ht := hr t (Finset.mem_insert_self ..)
      have hg : MeasurableSet[ℱ t] (G r) :=
        Finset.measurableSet_biUnion r fun i hi' => ℱ.mono (lt i hi').le _ (em i)
      let D := (A ∩ E t) \ G r
      have hm : MeasurableSet[ℱ t] D :=
        ((ℱ.mono (show (0 : ℝ≥0) ≤ t from bot_le) _ hA).inter (em t)).diff hg
      have hm' := ℱ.le t _ hm
      have hloc : (∫ ω in D, 2 * Y t ω ∂P) ≤ ∫ ω in D, M t ω ∂P := by
        refine setIntegral_mono_on ((hY.integrable t).const_mul 2).integrableOn
          (hM.integrable t).integrableOn hm' ?_
        intro ω hw
        have hh : Y t ω < M t ω / 2 := hw.1.2
        linarith
      rw [integral_const_mul,hM.setIntegral_eq ht hm] at hloc
      have eq : A ∩ G (insert t r) = (A ∩ G r) ∪ D := by
        ext ω
        constructor
        · rintro ⟨ha,hnew⟩
          by_cases hold : ω ∈ G r
          · exact Or.inl ⟨ha,hold⟩
          · obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp hnew
            rcases Finset.mem_insert.mp hi with hit | hir
            · subst i
              exact Or.inr ((Set.mem_sdiff ω).mpr ⟨⟨ha,he⟩,hold⟩)
            · exact (hold (Set.mem_iUnion₂.mpr ⟨i,hir,he⟩)).elim
        · rintro (⟨ha,hold⟩ | hd)
          · obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp hold
            exact ⟨ha,Set.mem_iUnion₂.mpr ⟨i,Finset.mem_insert_of_mem hi,he⟩⟩
          · obtain ⟨⟨ha,he⟩,_⟩ := (Set.mem_sdiff ω).mp hd
            exact ⟨ha,Set.mem_iUnion₂.mpr ⟨t,Finset.mem_insert_self ..,he⟩⟩
      have dis : Disjoint (A ∩ G r) D := disjoint_left.mpr fun _ x y => y.2 x.2
      rw [eq,setIntegral_union dis hm' (hY.integrable u).integrableOn
        (hY.integrable u).integrableOn,setIntegral_union dis hm' (hM.integrable u).integrableOn
        (hM.integrable u).integrableOn,mul_add]
      exact add_le_add (ih fun i hi' => hr i (Finset.mem_insert_of_mem hi'))
        ((mul_le_mul_of_nonneg_left (hY.setIntegral_le ht hm) (by norm_num : (0:ℝ) ≤ 2)).trans hloc)
  have ha := ℱ.le 0 _ hA
  have hmon : Monotone (fun n => A ∩ G (s n)) := by
    intro i j hij ω hw
    obtain ⟨t,ht,he⟩ := mem_iUnion₂.mp hw.2
    exact ⟨hw.1,mem_iUnion₂.mpr ⟨t,hs hij ht,he⟩⟩
  have lim (f : Ω → ℝ) (hf : Integrable f P) :
      Tendsto (fun n => ∫ ω in A ∩ G (s n), f ω ∂P) atTop (𝓝 (∫ ω in A ∩ B, f ω ∂P)) := by
    rw [hB,inter_iUnion]
    exact tendsto_setIntegral_of_monotone (fun n => ha.inter (gm (s n))) hmon hf.integrableOn
  have hh := le_of_tendsto_of_tendsto'
    ((lim _ (hY.integrable u)).const_mul 2) (lim _ (hM.integrable u)) (fun n => step _ (hu n))
  have hl : (∫ ω in A ∩ B, (M u - Y u) ω ∂P) ≤ ∫ ω in A, (M u - Y u) ω ∂P :=
    setIntegral_mono_set hd.integrableOn (ae_restrict_of_ae
      (hdom.mono fun ω hw => sub_nonneg.mpr hw)) (ae_of_all _ fun _ hw => hw.1)
  rw [integral_sub' (hM.integrable u).integrableOn (hY.integrable u).integrableOn] at hl
  linarith
#print axioms conditional_half_grid

open TopologicalSpace
theorem conditional_half_loss_ae {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {M Y : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hY : Supermartingale Y ℱ P)
    (u : ℝ≥0) (hdom : Y u ≤ᵐ[P] M u)
    (rm : ∀ᵐ ω ∂P, ∀ t < u, ContinuousWithinAt (fun v => M v ω) (Ici t) t)
    (ry : ∀ᵐ ω ∂P, ∀ t < u, ContinuousWithinAt (fun v => Y v ω) (Ici t) t) :
    P[{ω | ∃ t ≤ u, Y t ω < M t ω / 2}.indicator (M u) | ℱ 0] ≤ᵐ[P]
      fun ω => 2 * P[M u - Y u | ℱ 0] ω := by
  classical
  let d := denseSeq ℝ≥0
  let s := fun n => insert u (((Finset.range n).image d).filter (· ≤ u))
  let D := ⋃ n, ⋃ t ∈ s n, {ω | Y t ω < M t ω / 2}
  let B := {ω | ∃ t ≤ u, Y t ω < M t ω / 2}
  have hs : Monotone s := by
    intro i j hij
    exact Finset.insert_subset_insert u (Finset.filter_subset_filter _
      (Finset.image_mono d (Finset.range_mono hij)))
  have hu : ∀ n, ∀ t ∈ s n, t ≤ u := by
    intro n t ht
    rcases Finset.mem_insert.mp ht with rfl|h
    · exact le_rfl
    exact (Finset.mem_filter.mp h).2
  have hgrid := conditional_half_grid hM hY u hdom D s hs hu rfl
  have hi : B.indicator (M u) =ᵐ[P] D.indicator (M u) := by
    filter_upwards [rm, ry] with ω hmω hyω
    have heq : ω ∈ B ↔ ω ∈ D := by
      unfold B D
      simp only [mem_setOf_eq,mem_iUnion]
      constructor
      · rintro ⟨t,ht,h⟩
        rcases ht.eq_or_lt with rfl|hlt
        · exact ⟨0,_,Finset.mem_insert_self ..,h⟩
        have hy := (hyω t hlt).mono (Ioi_subset_Ici_self)
        have hm := (hmω t hlt).mono (Ioi_subset_Ici_self)
        have he : {v | Y v ω < M v ω / 2} ∈ 𝓝[>] t :=
          hy.tendsto.eventually_lt (hm.tendsto.div_const 2) h
        obtain ⟨b,hb,hI⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hlt).mp he
        obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
          (Set.nonempty_Ioo.mpr (lt_min (show t < b from hb) hlt))
        exact ⟨n+1,d n,Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self n)),
            (lt_min_iff.mp hn.2).2.le⟩),hI ⟨hn.1,(lt_min_iff.mp hn.2).1⟩⟩
      · rintro ⟨n,t,ht,h⟩
        refine ⟨t,?_,h⟩
        rcases Finset.mem_insert.mp ht with rfl|h'
        · exact le_rfl
        exact (Finset.mem_filter.mp h').2
    by_cases hw : ω ∈ B
    · rw [indicator_of_mem hw, indicator_of_mem (heq.mp hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (mt heq.mpr hw)]
  filter_upwards [condExp_congr_ae (m := ℱ 0) hi, hgrid] with ω hω hle
  exact hω.le.trans hle

theorem conditional_half_loss_exact {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {M Y : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hY : Supermartingale Y ℱ P)
    (u : ℝ≥0) (_nm : ∀ t ≤ u, 0 ≤ᵐ[P] M t) (_ny : ∀ t ≤ u, 0 ≤ᵐ[P] Y t)
    (hdom : ∀ t ≤ u, Y t ≤ᵐ[P] M t)
    (rm : ∀ᵐ ω ∂P, ∀ t < u, ContinuousWithinAt (fun v => M v ω) (Ici t) t)
    (ry : ∀ᵐ ω ∂P, ∀ t < u, ContinuousWithinAt (fun v => Y v ω) (Ici t) t) :
    P[{ω | ∃ t ≤ u, Y t ω < M t ω / 2}.indicator (M u) | ℱ 0] ≤ᵐ[P]
      fun ω => 2 * P[M u - Y u | ℱ 0] ω :=
  conditional_half_loss_ae hM hY u (hdom u le_rfl) rm ry

#print axioms conditional_half_loss_ae
#print axioms conditional_half_loss_exact
end Group01Cross
