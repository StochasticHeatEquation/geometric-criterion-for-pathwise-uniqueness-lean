import CMSlice

/-! Countably many right cuts are enough for a real coefficient. The
section of a completed history is used only almost everywhere in the start.
No claim is needed about all events simultaneously. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
open Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {E : Type*} [n : MeasurableSpace E]
    (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem slice_before {t s : ℝ≥0} (hts : t < s)
    {f : Sample W ν → ℝ} (hf : Measurable[history W ν t] f) :
    ∀ᵐ a ∂ν, Measurable[F s] (f ∘ slice W ν a) := by
  have hle : history W ν t ≤ aug (law W ν) (raw W ν s) := by
    unfold Canon.history usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le s (iInf_le_of_le hts le_rfl)
  have hs (S : MeasurableSpace.countableGeneratingSet ℝ) :
      ∀ᵐ a ∂ν, MeasurableSet[F s] ((f ∘ slice W ν a) ⁻¹' S.val) := by
    have hS := MeasurableSpace.measurableSet_countableGeneratingSet S.property
    obtain ⟨T,hT,he⟩ := hle _ (hf hS)
    filter_upwards [down W ν he] with a h
    have hr : @Measurable Ω (Ω × E) (F s) ((F s).prod n) (fun ω => (ω,a)) := by
      let : MeasurableSpace Ω := F s
      exact measurable_id.prodMk measurable_const
    exact (aug_filter (P:=P) F s) _ ⟨_,hr (encode_at W ν s hT),h⟩
  letI : Countable (MeasurableSpace.countableGeneratingSet ℝ) :=
    MeasurableSpace.countable_countableGeneratingSet.to_subtype
  filter_upwards [ae_all_iff.mpr hs] with a h
  rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α:=ℝ)]
  let : MeasurableSpace Ω := F s
  exact measurable_generateFrom (fun S hS => h ⟨S,hS⟩)

theorem slice_past {t : ℝ≥0} {f : Sample W ν → ℝ}
    (hf : Measurable[history W ν t] f) :
    ∀ᵐ a ∂ν, Measurable[F t] (f ∘ slice W ν a) := by
  let q := TopologicalSpace.denseSeq ℝ≥0
  have hh (i : ℕ) : ∀ᵐ a ∂ν, t < q i → Measurable[F (q i)] (f ∘ slice W ν a) := by
    by_cases h : t < q i
    · exact (slice_before W ν h hf).mono fun _ ha _ => ha
    · exact ae_of_all _ fun _ ht => (h ht).elim
  filter_upwards [ae_all_iff.mpr hh] with a ha
  intro S hS
  apply @Filtration.IsRightContinuous.RC _ _ _ _ F _ t
  rw [Filtration.rightCont_eq]
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro s
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro hts
  obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.mpr hts)
  exact F.mono hi.2.le _ (ha i hi.1 hS)

theorem slice_coeff {t : ℝ≥0} {f : Sample W ν → ℝ}
    (hf : Measurable[history W ν t] f) (hl : MemLp f 2 (law W ν)) :
    ∀ᵐ a ∂ν, Measurable[F t] (f ∘ slice W ν a) ∧ MemLp (f ∘ slice W ν a) 2 P := by
  have hm := hf.mono ((history W ν).le t) le_rfl
  have hb := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num) hl.aestronglyMeasurable).mp hl.eLpNorm_lt_top
  filter_upwards [slice_past W ν hf,slice_finite W ν (hm.eNorm.pow_const _) hb.ne] with a ha h
  have hm' : AEStronglyMeasurable (f ∘ slice W ν a) P := (ha.mono (F.le t) le_rfl).aestronglyMeasurable
  exact ⟨ha,(memLp_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num) (by norm_num) hm').mpr h⟩

theorem slice_grid (r : GridRep (law W ν) (history W ν)) :
    ∀ᵐ a ∂ν, ∃ b : GridRep P F,
      (∀ t ω y, b.grid.field b.data t ω y =
        r.grid.field r.data t (slice W ν a ω) y) ∧
      (∀ ω, b.grid.integral b.data W ω =
        r.grid.integral r.data (driver W ν) (slice W ν a ω)) := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    slice_coeff W ν ((r.data i).measurable j) ((r.data i).squareIntegrable j)] with a h
  let d : r.grid.Data P F := fun i =>
    ⟨(r.data i).count,(r.data i).cell,fun j => (r.data i).coeff j ∘ slice W ν a,
      fun j => (h i j).1,fun j => (h i j).2⟩
  exact ⟨⟨r.count,r.grid,d⟩,fun _ _ _ => rfl,fun _ => rfl⟩

end DotCM.Mix
#check @DotCM.Mix.slice_before
#print axioms DotCM.Mix.slice_before
#check @DotCM.Mix.slice_past
#print axioms DotCM.Mix.slice_past
#check @DotCM.Mix.slice_coeff
#print axioms DotCM.Mix.slice_coeff
#check @DotCM.Mix.slice_grid
#print axioms DotCM.Mix.slice_grid
