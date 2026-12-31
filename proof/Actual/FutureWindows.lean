import Actual.Usual
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory
variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F)
  {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {Y : Λ → Ω}

theorem future_le (s : ℝ≥0) : futureCounts D.count s ≤ m :=
  iSup_le fun A => (D.measurable A.val).comap_le

theorem future_anti : Antitone (futureCounts D.count) :=
  fun _ _ h => iSup_le fun A =>
    le_iSup_of_le ⟨A.val,fun p hp => lt_of_le_of_lt h (A.property p hp)⟩ le_rfl

omit l in
theorem counts_comap (Y : Λ → Ω) (t : ℝ≥0) :
    futureCounts (fun A => D.count A ∘ Y) t = (futureCounts D.count t).comap Y := by
  unfold futureCounts
  rw [MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]

/-- No positive time buffer is imposed on a finite-intensity set.
Countable additivity and the count versions identify its count a.s. -/
theorem no_buffer (hy : MeasurePreserving Y Q P) (t : ℝ≥0) :
    futureCounts (fun A => D.count A ∘ Y) t ≤
      aug Q (⨆ s : Ioi t, (futureCounts D.count s).comap Y) := by
  obtain ⟨u,hu,hut,ht⟩ := exists_seq_strictAnti_tendsto t
  let J := ⨆ s : Ioi t, (futureCounts D.count s).comap Y
  apply iSup_le
  rintro ⟨A,hA⟩
  let B (n : ℕ) : Window δ := ⟨A.carrier ∩ {p | u n < p.1},
    A.measurable.inter (measurableSet_lt measurable_const measurable_fst),
    ne_top_of_le_ne_top A.finite (measure_mono inter_subset_left)⟩
  have hB : Monotone (fun n => (B n).carrier) :=
    fun _ _ h _ hp => ⟨hp.1,lt_of_le_of_lt (hu.antitone h) hp.2⟩
  have he : (⋃ n, (B n).carrier) = A.carrier := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro p hp
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (hA p hp))).exists
    exact mem_iUnion.mpr ⟨n,hp,hn⟩
  have hg (n : ℕ) : Measurable[J] (D.count (B n) ∘ Y) := by
    apply Measurable.of_comap_le
    rw [← MeasurableSpace.comap_comp]
    refine le_iSup_of_le (⟨u n,hut n⟩ : Ioi t) (MeasurableSpace.comap_mono ?_)
    exact le_iSup_of_le ⟨B n,fun _ hp => hp.2⟩ le_rfl
  have emb : MeasurableEmbedding (fun n : ℕ => (n : ℝ≥0∞)) :=
    ⟨Nat.cast_injective,measurable_of_countable _,fun _ _ => (Set.to_countable _).image _ |>.measurableSet⟩
  let : MeasurableSpace Λ := l
  apply Measurable.comap_le
  apply emb.measurable_comp_iff.mp
  refine aug_meas (Measurable.iSup fun n => emb.measurable.comp (hg n)) ?_
  filter_upwards [hy.quasiMeasurePreserving.ae (D.version A),
    hy.quasiMeasurePreserving.ae (ae_all_iff.mpr fun n => D.version (B n))] with z ha hb
  change (D.count A (Y z) : ℝ≥0∞) = ⨆ n, (D.count (B n) (Y z) : ℝ≥0∞)
  rw [← ha,← he,hB.measure_iUnion]
  exact iSup_congr hb

end SHEClosed.Actual.Tight
