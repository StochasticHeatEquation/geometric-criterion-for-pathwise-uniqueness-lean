import Unified.Local16.Order

/-! A jointly predictable version of the positive part of a left limit.
The formula uses only countably many past evaluations, so the process
need only have càdlàg paths off a null set. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {Z : ℝ≥0 → Ω → ℝ}

private def past (Z : ℝ≥0 → Ω → ℝ) (q : ℝ≥0) (p : ℝ≥0 × Ω) : ℝ≥0∞ :=
  if q < p.1 then ENNReal.ofReal (Z q p.2) else 0

private theorem past_pred (h : Adapted F Z) (q : ℝ≥0) : Measurable[F.predictable] (past Z q) := by
  apply measurable_of_Ioi
  intro r
  convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := q)
    ((h q).ennreal_ofReal (measurableSet_Ioi (a := r))) using 1
  ext p
  by_cases hp : q < p.1 <;> simp [past,hp]

def upperLeft (Z : ℝ≥0 → Ω → ℝ) (p : ℝ≥0 × Ω) : ℝ≥0∞ :=
  ⨅ i : ℕ, if denseSeq ℝ≥0 i < p.1 then
    ⨆ j : ℕ, if denseSeq ℝ≥0 i < denseSeq ℝ≥0 j then past Z (denseSeq ℝ≥0 j) p else 0
  else ∞

theorem upperLeft_pred (h : Adapted F Z) : Measurable[F.predictable] (upperLeft Z) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
    apply measurable_of_Ioi
    intro s
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ using 1
    ext p
    simp
  unfold upperLeft
  refine Measurable.iInf fun (i : ℕ) => Measurable.ite
    (measurableSet_lt (measurable_const (a := denseSeq ℝ≥0 i)) hm)
    (Measurable.iSup fun (j : ℕ) => ?_) measurable_const
  by_cases hij : denseSeq ℝ≥0 i < denseSeq ℝ≥0 j
  · simpa only [ite_eq_left hij] using past_pred h (denseSeq ℝ≥0 j)
  · simp only [ite_eq_right hij]
    exact measurable_const

omit m in
theorem upperLeft_eq {ω : Ω} (hc : IsCadlag (fun t => Z t ω)) {t : ℝ≥0} (ht : 0 < t) :
    upperLeft Z (t,ω) = ENNReal.ofReal (Function.leftLim (fun u => Z u ω) t) := by
  have hl := ENNReal.tendsto_ofReal (hc.tendsto_nhdsLT_leftLim t)
  apply le_antisymm
  · by_contra! h
    obtain ⟨r,hr,hr'⟩ := exists_between h
    obtain ⟨u,hu,hu'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp
      (hl.eventually (gt_mem_nhds hr))
    obtain ⟨_,⟨i,rfl⟩,hui,hit⟩ := (denseRange_denseSeq ℝ≥0).exists_between hu
    apply hr'.not_ge
    unfold upperLeft
    refine iInf_le_of_le i ?_
    rw [ite_eq_left hit]
    refine iSup_le fun j => ?_
    split_ifs with hj
    · by_cases hjt : denseSeq ℝ≥0 j < t
      · rw [past,ite_eq_left hjt]
        exact le_of_lt (hu' ⟨hui.trans hj,hjt⟩)
      · simp [past,hjt]
    · exact zero_le
  · unfold upperLeft
    refine le_iInf fun i => ?_
    split_ifs with hit
    · by_contra! h
      obtain ⟨u,hu,hu'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp
        (hl.eventually (lt_mem_nhds h))
      obtain ⟨_,⟨j,rfl⟩,hv,hjt⟩ := (denseRange_denseSeq ℝ≥0).exists_between (max_lt hu hit)
      have hj := max_lt_iff.mp hv
      have hh := hu' ⟨hj.1,hjt⟩
      simp only [mem_ofPred_eq] at hh
      apply (not_le_of_gt hh)
      refine le_iSup_of_le j ?_
      rw [ite_eq_left hj.2,past,ite_eq_left hjt]
    · exact le_top

end Unified.Local16
