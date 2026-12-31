import Unified.Local16.LogMartingale

/-! The cumulative clock stopped at a deterministic horizon is jointly
predictable, including on paths with infinite clock. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

theorem cum_past (g : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    cum g t = ⨆ i : ℕ, if denseSeq ℝ≥0 i < t then cum g (denseSeq ℝ≥0 i) else 0 := by
  let : NullSingletonClass timeMeasure := by
    have he := NNReal.isEmbedding_coe.measurableEmbedding
      (by rw [NNReal.range_coe]; exact measurableSet_Ici)
    refine ⟨fun r => ?_⟩
    rw [timeMeasure,Measure.comap_apply _ he.injective (fun _ hs => he.measurableSet_image' hs)
      _ (measurableSet_singleton _),image_singleton,measure_singleton]
  let u := fun i : ℕ => if denseSeq ℝ≥0 i < t then denseSeq ℝ≥0 i else 0
  have hd : Directed (· ⊆ ·) (fun i => Ioc (0:ℝ≥0) (u i)) := by
    intro i j
    rcases le_total (u i) (u j) with h|h
    · exact ⟨j,Ioc_subset_Ioc_right h,Subset.rfl⟩
    · exact ⟨i,Subset.rfl,Ioc_subset_Ioc_right h⟩
  have he : Ioo 0 t = ⋃ i, Ioc 0 (u i) := by
    ext r
    rw [mem_iUnion]
    constructor
    · intro h
      obtain ⟨_,⟨i,rfl⟩,hr,ht⟩ := (denseRange_denseSeq ℝ≥0).exists_between h.2
      exact ⟨i,h.1,by simpa [u,ht] using hr.le⟩
    · rintro ⟨i,hi⟩
      refine ⟨hi.1,?_⟩
      have h := hi.2
      unfold u at h
      split_ifs at h with h'
      · exact h.trans_lt h'
      · exact (hi.1.not_ge h).elim
  unfold cum
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,he,setLIntegral_iUnion_of_directed _ hd]
  refine iSup_congr fun i => ?_
  by_cases h : denseSeq ℝ≥0 i < t <;> simp [u,h]

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {a : Index} {R : Ω → ℝ≥0 → ℝ → ℝ}

theorem clock_past (hp : MarkedPredictable F (driver R)) (a : Index) (T : ℝ≥0) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => amplitudeClock a R 0 (min p.1 T) p.2) := by
  let K := fun t => amplitudeClock a R 0 (min t T)
  let U := fun q (p : ℝ≥0 × Ω) => if q < p.1 then K q p.2 else 0
  have hk (q) : Measurable[F q] (K q) :=
    ((clock_adapted hp a) _).mono (F.mono (min_le_left ..)) le_rfl
  have hu (q) : Measurable[F.predictable] (U q) := by
    apply measurable_of_Ioi
    intro r
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := q)
      ((hk q) (measurableSet_Ioi (a := r))) using 1
    ext p
    by_cases h : q < p.1 <;> simp [U,h]
  convert Measurable.iSup (fun i : ℕ => hu (denseSeq ℝ≥0 i)) using 1
  funext p
  let g := (Ioc 0 T).indicator (fun r => powerRate a R (r,p.2))
  have he (r) : K r p.2 = cum g r := by
    have h : Ioc (0:ℝ≥0) T ∩ Ioc 0 r = Ioc 0 (min r T) := by
      ext x
      simp only [mem_inter_iff,mem_Ioc,le_min_iff]
      tauto
    unfold cum g
    rw [lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,h]
    rfl
  change K p.1 p.2 = _
  rw [he,cum_past]
  refine iSup_congr fun i => ?_
  simp only [U,he]

end Unified.Local16
