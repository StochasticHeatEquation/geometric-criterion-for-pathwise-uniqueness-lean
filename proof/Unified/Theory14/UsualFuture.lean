import Unified.Theory14.Usual

/-! Adapted from Actual.FutureWindows and LiftDriver.right_future.
For actual restrictions, removal of a time buffer is pathwise. -/
open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory14.Source.Lift

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
    {D : Finset ℤ} {δ : Measure Raw} [SigmaFinite δ] {Y : Ω → Space D}

def driver (Y : Ω → Space D) (i : ℤ) (ω : Ω) := noise D i (Y ω)

@[instance_reducible]
def later (Y : Ω → Space D) (s : ℝ≥0) :=
  (MeasurableSpace.comap (panel D (past s)ᶜ) inferInstance).comap Y

theorem later_le (hy : Measurable Y) (s : ℝ≥0) : later Y s ≤ m :=
  (MeasurableSpace.comap_mono (panel_meas D (past_meas s).compl).comap_le).trans
    hy.comap_le

omit m in
theorem later_anti (Y : Ω → Space D) : Antitone (later Y) := by
  intro s t h
  exact MeasurableSpace.comap_mono (panel_mono D (past_meas t).compl
    (compl_subset_compl.mpr fun _ hp => le_trans hp h))

omit m in
theorem later_known (Y : Ω → Space D) (s : ℝ≥0) :
    Measurable[later Y s] (fun ω => panel D (past s)ᶜ (Y ω)) := by
  apply Measurable.of_comap_le
  rw [later,MeasurableSpace.comap_comp]
  exact le_rfl

omit m in
theorem no_buffer (Y : Ω → Space D) (t : ℝ≥0) :
    later Y t ≤ ⨆ s : Ioi t, later Y s := by
  obtain ⟨u,hu,hut,ht⟩ := exists_seq_strictAnti_tendsto t
  let : MeasurableSpace Ω := ⨆ s : Ioi t, later Y s
  have hm (n : ℕ) : Measurable (fun ω => panel D (past (u n))ᶜ (Y ω)) :=
    (later_known Y (u n)).mono (le_iSup (fun s : Ioi t => later Y s) ⟨u n,hut n⟩) le_rfl
  rw [later,MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply measurable_pi_iff.mpr
  intro i
  apply Measure.measurable_of_measurable_coe
  intro B mb
  let U (n : ℕ) := B ∩ (past (u n))ᶜ
  have hU : Monotone U := fun _ _ hn _ hp =>
    ⟨hp.1,fun h => hp.2 (le_trans h (hu.antitone hn))⟩
  have he : (⋃ n, U n) = B ∩ (past t)ᶜ := by
    ext p
    constructor
    · intro hp
      obtain ⟨n,hn⟩ := mem_iUnion.mp hp
      exact ⟨hn.1,fun h => hn.2 (le_trans h (hut n).le)⟩
    · intro hp
      obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show t < p.1 from lt_of_not_ge hp.2))).exists
      exact mem_iUnion.mpr ⟨n,hp.1,hn.not_ge⟩
  have eq (ω : Ω) : panel D (past t)ᶜ (Y ω) i B =
      ⨆ n, panel D (past (u n))ᶜ (Y ω) i B := by
    simp only [panel,slice,Measure.restrict_apply mb]
    rw [← he,hU.measure_iUnion]
  simp only [Function.comp_def,eq]
  exact Measurable.iSup fun n =>
    (Measure.measurable_coe mb).comp ((measurable_pi_apply i).comp (hm n))

def recorded (hy : Measurable Y) : Filtration ℝ≥0 m where
  seq t := ((history D) t).comap Y
  mono' _ _ h := MeasurableSpace.comap_mono ((history D).mono h)
  le' t := (MeasurableSpace.comap_mono ((history D).le t)).trans hy.comap_le

theorem recorded_future (hy : MeasurePreserving Y Q (law D δ)) (t : ℝ≥0) :
    Indep (recorded hy.measurable t) (later Y t) Q := by
  rw [Indep_iff]
  rintro _ _ ⟨s,hs,rfl⟩ ⟨u,hu,rfl⟩
  have ms := (history D).le t _ hs
  have mu := (panel_meas D (past_meas t).compl).comap_le _ hu
  rw [← preimage_inter,hy.measure_preimage (ms.inter mu).nullMeasurableSet,
    hy.measure_preimage ms.nullMeasurableSet,hy.measure_preimage mu.nullMeasurableSet]
  exact (Indep_iff _ _ _).mp (future D δ t) s u hs hu

variable [IsProbabilityMeasure Q] [Q.IsComplete]

theorem right_future (hy : MeasurePreserving Y Q (law D δ)) (t : ℝ≥0) :
    Indep (usual Q (recorded hy.measurable) t) (later Y t) Q := by
  let G := usual Q (recorded hy.measurable) t
  let : MeasurableSpace Ω := m
  let H := fun s : Ioi t => later Y s
  have hl (s : Ioi t) : G ≤ aug Q (recorded hy.measurable s) := by
    unfold G usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le s.val (iInf_le_of_le s.property le_rfl)
  have hm : Antitone H := fun _ _ h => later_anti Y h
  have hf (s : Ioi t) : Indep (H s) G Q :=
    indep_of_indep_of_le (aug_indep (recorded_future hy s)).symm (le_aug Q _) (hl s)
  have he := indep_iSup_of_antitone hf (fun s => later_le hy.measurable s)
    ((usual Q (recorded hy.measurable)).le t) hm
  exact indep_of_indep_of_le he.symm le_rfl (no_buffer Y t)

omit [IsProbabilityMeasure Q] in
theorem usual_adapted (hy : MeasurePreserving Y Q (law D δ)) (i : ↥D) (t : ℝ≥0) :
    Measurable[usual Q (recorded hy.measurable) t]
      (fun ω => (driver Y i.val ω).restrict (past t)) :=
  (adapted i t).comp (Measurable.of_comap_le (le_usual (P := Q) (recorded hy.measurable) t))

end Unified.Theory14.Source.Lift
