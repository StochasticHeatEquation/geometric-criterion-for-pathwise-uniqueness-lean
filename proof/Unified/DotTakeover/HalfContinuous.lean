import Unified.DotTakeover.HalfExact

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped NNReal

namespace Group02Cross
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {M Y : ℝ≥0 → Ω → ℝ}

/-- The actual event is equal almost everywhere to an event known at u.
No completeness assumption on the filtration is needed. -/
theorem half_event_terminal (hM : Martingale M ℱ P) (hY : Supermartingale Y ℱ P)
    (u : ℝ≥0)
    (rm : ∀ᵐ ω ∂P, ∀ t < u, ContinuousWithinAt (fun v => M v ω) (Ici t) t)
    (ry : ∀ᵐ ω ∂P, ∀ t < u, ContinuousWithinAt (fun v => Y v ω) (Ici t) t) :
    ∃ D : Set Ω, MeasurableSet[ℱ u] D ∧
      {ω | ∃ t ∈ Icc 0 u, Y t ω < M t ω / 2} =ᵐ[P] D := by
  let E : ℝ≥0 → Set Ω := fun t => {ω | Y t ω < M t ω / 2}
  let d := denseSeq ℝ≥0
  have em (t : ℝ≥0) (ht : t ≤ u) : MeasurableSet[ℱ u] (E t) := by
    apply ℱ.mono ht
    exact measurableSet_lt (hY.stronglyAdapted t).measurable
      ((hM.stronglyAdapted t).measurable.div_const 2)
  refine ⟨E u ∪ ⋃ n : ℕ, E (min (d n) u),
    (em u le_rfl).union (MeasurableSet.iUnion fun n => em _ (min_le_right _ _)), ?_⟩
  filter_upwards [rm,ry] with ω hMω hYω
  constructor
  · rintro ⟨t,ht,h⟩
    rcases ht.2.eq_or_lt with heq | hlt
    · subst t
      exact Or.inl h
    have hy := (hYω t hlt).mono Ioi_subset_Ici_self
    have hm := (hMω t hlt).mono Ioi_subset_Ici_self
    have he : {v | Y v ω < M v ω / 2} ∈ 𝓝[>] t :=
      hy.tendsto.eventually_lt (hm.tendsto.div_const 2) h
    obtain ⟨b,hb,hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hlt).mp he
    obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (Set.nonempty_Ioo.mpr (lt_min (show t < b from hb) hlt))
    have hn' : d n < b ∧ d n < u := lt_min_iff.mp hn.2
    refine Or.inr (mem_iUnion.mpr ⟨n,?_⟩)
    rw [min_eq_left hn'.2.le]
    exact hsub ⟨hn.1,hn'.1⟩
  · rintro (hu | hd)
    · exact ⟨u,⟨bot_le,le_rfl⟩,hu⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hd
    exact ⟨min (d n) u,⟨bot_le,min_le_right _ _⟩,hn⟩

/-- Original continuous-time event, with explicit integrability of both
conditional expectation inputs, including the exceptional paths. -/
theorem conditional_half_loss (hM : Martingale M ℱ P) (hY : Supermartingale Y ℱ P)
    (u : ℝ≥0) (nm : ∀ t ≤ u, 0 ≤ᵐ[P] M t) (ny : ∀ t ≤ u, 0 ≤ᵐ[P] Y t)
    (dom : ∀ t ≤ u, Y t ≤ᵐ[P] M t)
    (rm : ∀ᵐ ω ∂P, ∀ t < u, ContinuousWithinAt (fun v => M v ω) (Icc t u) t)
    (ry : ∀ᵐ ω ∂P, ∀ t < u, ContinuousWithinAt (fun v => Y v ω) (Icc t u) t) :
    let B := {ω | ∃ t ∈ Icc 0 u, Y t ω < M t ω / 2}
    NullMeasurableSet B P ∧
    Integrable (M u * B.indicator (1 : Ω → ℝ)) P ∧
    Integrable (M u - Y u) P ∧
    P[M u * B.indicator (1 : Ω → ℝ) | ℱ 0] ≤ᵐ[P]
      fun ω => 2 * P[M u - Y u | ℱ 0] ω := by
  classical
  let B := {ω | ∃ t ∈ Icc 0 u, Y t ω < M t ω / 2}
  have right (X : ℝ≥0 → Ω → ℝ)
      (hX : ∀ᵐ ω ∂P, ∀ t < u, ContinuousWithinAt (fun v => X v ω) (Icc t u) t) :
      ∀ᵐ ω ∂P, ∀ t < u, ContinuousWithinAt (fun v => X v ω) (Ici t) t := by
    filter_upwards [hX] with ω hω
    intro t ht
    exact (hω t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht)
  have rM := right M rm
  have rY := right Y ry
  obtain ⟨D,hD,hBD⟩ := half_event_terminal hM hY u rM rY
  have hb : NullMeasurableSet B P :=
    (ℱ.le u D hD).nullMeasurableSet.congr hBD.symm
  have hmul : M u * B.indicator (1 : Ω → ℝ) = B.indicator (M u) := by
    funext ω
    by_cases hw : ω ∈ B <;> simp [hw]
  have hset : B = {ω | ∃ t ≤ u, Y t ω < M t ω / 2} := by
    ext ω
    simp [B, Set.mem_Icc]
  have hint : Integrable (M u * B.indicator (1 : Ω → ℝ)) P := by
    rw [hmul]
    exact (hM.integrable u).indicator₀ hb
  refine ⟨hb, hint, (hM.integrable u).sub (hY.integrable u), ?_⟩
  change P[M u * B.indicator (1 : Ω → ℝ) | ℱ 0] ≤ᵐ[P] _
  rw [hmul,hset]
  exact Group01Cross.conditional_half_loss_exact hM hY u nm ny dom rM rY

#print axioms Group02Cross.half_event_terminal
#print axioms Group02Cross.conditional_half_loss
end Group02Cross
