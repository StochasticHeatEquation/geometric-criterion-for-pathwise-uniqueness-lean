import DF5R3JointCuts

/-! Completion and right-continuous augmentation of the joint past.
The second density is visible in the very same filtration used by the driver. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

variable {Ω B : Type*} [m : MeasurableSpace Ω] [mB : MeasurableSpace B]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  {L : Ω → B} {Z : Ω → Duo}

def current₂ (hz : Measurable Z) : Filtration ℝ≥0 m where
  seq := now₂ Z
  mono' := now₂_mono Z
  le' := now₂_le hz

theorem both_future [P.IsComplete] (hz : Measurable Z) (hi : Factors₂ P Z)
    (t : ℝ≥0) : Indep (usual P (current₂ hz) t) (aug P (futureGap (Prod.fst ∘ Z) t)) P := by
  let G := usual P (current₂ hz) t
  let : MeasurableSpace Ω := m
  have hl (u : Ioi t) : G ≤ aug P (now₂ Z u) := by
    unfold G usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le u.val (iInf_le_of_le u.property le_rfl)
  have hm : Antitone (fun u : Ioi t => later (Prod.fst ∘ Z) u) := fun _ _ h => later_anti (Prod.fst ∘ Z) h
  have hf (u : Ioi t) : Indep (later (Prod.fst ∘ Z) u) G P :=
    indep_of_indep_of_le (aug_indep (hi u.val)).symm (le_aug P _) (hl u)
  have hb (u : Ioi t) : later (Prod.fst ∘ Z) u ≤ m := ((after_cont u).measurable.comp hz.fst).comap_le
  have he : Indep (futureGap (Prod.fst ∘ Z) t) G P :=
    indep_iSup_of_antitone hf hb ((usual P (current₂ hz)).le t) hm
  exact indep_of_indep_of_le (aug_indep he.symm) (le_aug P G) le_rfl

theorem joint_raw [P.IsComplete] (hz : Measurable Z) (hi : Factors₂ P Z) :
    RawRealization P (usual P (current₂ hz)) (Prod.fst ∘ Z) ∧
    (∀ t, seen (Prod.snd ∘ Z) t ≤ usual P (current₂ hz) t) := by
  have h := le_usual (P:=P) (current₂ hz)
  have left (t : ℝ≥0) : now (Prod.fst ∘ Z) t ≤ usual P (current₂ hz) t :=
    (show now (Prod.fst ∘ Z) t ≤ now₂ Z t from le_sup_left).trans (h t)
  have hf : pastFilter (show Measurable (Prod.fst ∘ Prod.fst ∘ Z) from hz.fst.fst) ≤
      usual P (current₂ hz) := fun t => (seen_now (Prod.fst ∘ Z) t).trans (left t)
  have hi' : Factors P (Prod.fst ∘ Z) := fun t =>
    indep_of_indep_of_le (hi t) le_sup_left le_rfl
  refine ⟨⟨inferInstance,inferInstance,hi',hf,fun t => (now_kept hz.fst t).mono (left t) le_rfl,
    fun i c hc => (raw_known (Z:=Prod.fst ∘ Z) i hc).mono (left _) le_rfl,both_future hz hi,
    display_pred hf,display_local hf,path_display hf⟩,?_⟩
  intro t
  have right : now (second ∘ Z) t ≤ now₂ Z t := le_sup_right
  exact (seen_now (second ∘ Z) t).trans (right.trans (h t))

abbrev Samples₂ (ν : ProbabilityMeasure Duo) := NullMeasurableSpace Duo (ν : Measure Duo)
abbrev law₂ (ν : ProbabilityMeasure Duo) : Measure (Samples₂ ν) := (ν : Measure Duo).completion
def record₂ (ν : ProbabilityMeasure Duo) (z : Samples₂ ν) : Duo := z

instance prob₂ (ν : ProbabilityMeasure Duo) : IsProbabilityMeasure (law₂ ν) :=
  ⟨measure_univ (μ:=(ν : Measure Duo))⟩

theorem record_meas (ν : ProbabilityMeasure Duo) : Measurable (record₂ ν) :=
  (measurable_id.nullMeasurable (μ:=(ν : Measure Duo))).measurable'

theorem record_map (ν : ProbabilityMeasure Duo) : (law₂ ν).map (record₂ ν) = ν := by
  ext s hs
  rw [Measure.map_apply (record_meas ν) hs]
  rfl

theorem record_factors {ν : ProbabilityMeasure Duo} (hi : Factors₂ (ν : Measure Duo) id) :
    Factors₂ (law₂ ν) (record₂ ν) := by
  intro t
  rw [Indep_iff]
  exact (Indep_iff _ _ _).mp (hi t)

abbrev filt₂ (ν : ProbabilityMeasure Duo) := usual (law₂ ν) (current₂ (record_meas ν))
abbrev leftField (ν : ProbabilityMeasure Duo) := display (Prod.fst ∘ Prod.fst ∘ record₂ ν)
abbrev rightField (ν : ProbabilityMeasure Duo) := display (Prod.snd ∘ record₂ ν)

variable (W : WhiteNoise P F)

def whiteDuo (W : WhiteNoise P F) (u v : Paths.Field Ω) (ω : Ω) : Duo :=
  (whitePair W u ω,path v ω)

theorem driver₂ {ν : ProbabilityMeasure Duo}
    (hi : Factors₂ (ν : Measure Duo) id)
    (h : (ν : Measure Duo).map raw = P.map (Limit.white W)) :
    ∃ V : WhiteNoise (law₂ ν) (filt₂ ν), Limit.white V =ᵐ[law₂ ν] raw ∘ record₂ ν ∧
      (∀ t, seen (Prod.fst ∘ Prod.fst ∘ record₂ ν) t ≤ filt₂ ν t) ∧
      (∀ t, seen (Prod.snd ∘ record₂ ν) t ≤ filt₂ ν t) := by
  obtain ⟨hr,hv⟩ := joint_raw (record_meas ν) (record_factors hi)
  have hz : Measurable (Prod.fst ∘ record₂ ν) := (record_meas ν).fst
  have hm : (law₂ ν).map (raw ∘ record₂ ν) = P.map (Limit.white W) := by
    rw [← Measure.map_map meas_raw (record_meas ν),record_map,h]
  have hg : GridLaw (law₂ ν) (raw ∘ record₂ ν) := by
    intro I hI p w
    exact grid_congr (P:=P) (F:=F) W (Q:=law₂ ν)
      (R:=raw ∘ record₂ ν) hz.snd hm p w
  have hc : ∀ᵐ ω ∂law₂ ν, canonicalRaw ((Prod.fst ∘ record₂ ν) ω).2 = ((Prod.fst ∘ record₂ ν) ω).2 := by
    have hs : MeasurableSet {a : ArrayR | canonicalRaw a = a} :=
      measurableSet_eq_fun canonical_cont.measurable measurable_id
    have hraw : Measurable (raw ∘ record₂ ν) := hz.snd
    apply (ae_map_iff (μ:=law₂ ν) hraw.aemeasurable hs).mp
    rw [hm]
    exact (ae_map_iff (white_meas W).aemeasurable hs).mpr
      (ae_of_all _ fun ω => canonical_fixed ω)
  let V := realize_white hz hg hr
  have hw : Limit.white V =ᵐ[law₂ ν] raw ∘ record₂ ν :=
    (white_array hz hg hr).symm.trans hc
  exact ⟨V,hw,hr.visible,hv⟩

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.both_future
#print axioms SHEUnified.Group11.Fibre.DF5.both_future
#check @SHEUnified.Group11.Fibre.DF5.joint_raw
#print axioms SHEUnified.Group11.Fibre.DF5.joint_raw
#check @SHEUnified.Group11.Fibre.DF5.record_map
#print axioms SHEUnified.Group11.Fibre.DF5.record_map
#check @SHEUnified.Group11.Fibre.DF5.driver₂
#print axioms SHEUnified.Group11.Fibre.DF5.driver₂
