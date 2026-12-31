import Actual.Cuts
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace

variable [P.IsComplete]

def completed (P : Measure Ω) [P.IsComplete] (G : Filtration ℝ≥0 m) : Filtration ℝ≥0 m where
  seq t := aug P (G t)
  mono' _ _ h := aug_mono (G.mono h)
  le' t := aug_le (G.le t)

def usual (P : Measure Ω) [P.IsComplete] (G : Filtration ℝ≥0 m) :=
  (completed P G).rightCont

instance usual_rc (G : Filtration ℝ≥0 m) : (usual P G).IsRightContinuous := by
  unfold usual
  infer_instance

instance usual_complete (G : Filtration ℝ≥0 m) : (usual P G).IsComplete P where
  measurableSet_of_null := by
    intro s hs t
    apply (completed P G).le_rightCont t
    refine ⟨∅,@MeasurableSet.empty Ω (G t),?_⟩
    filter_upwards [show ∀ᵐ ω ∂P, ω ∉ s from by simpa [ae_iff] using hs] with ω hw
    simp [hw]

theorem le_usual (G : Filtration ℝ≥0 m) : G ≤ usual P G :=
  fun t => (le_aug P (G t)).trans ((completed P G).le_rightCont t)

omit [P.IsComplete] m in
theorem raw_known {Z : Ω → State} (i : ℕ) {c : Node} (hc : 2 ≤ c.1) :
    Measurable[now Z (stop i c)] (fun ω => (Z ω).2 (address i c)) := by
  have hm : Measurable[now Z (stop i c)] (before (stop i c) ∘ Z) := Measurable.of_comap_le le_rfl
  simpa only [Function.comp_def,before,pastRaw,ite_eq_left (And.intro hc (le_refl (stop i c)))] using
    (measurable_pi_apply (i,c)).comp hm.snd

@[instance_reducible] def futureGap (Z : Ω → State) (t : ℝ≥0) :=
  ⨆ u : Ioi t, later Z u

omit [P.IsComplete] m in
theorem later_known {Z : Ω → State} (t : ℝ≥0) (i : ℕ) {c : Node}
    (hc : 2 ≤ c.1) (ht : t < start i c) :
    Measurable[futureGap Z t] (fun ω => (Z ω).2 (address i c)) := by
  have hm : Measurable[later Z (start i c)] (afterCut (start i c) ∘ Z) := Measurable.of_comap_le le_rfl
  have hl : later Z (start i c) ≤ futureGap Z t := le_iSup (fun u : Ioi t => later Z u) ⟨_,ht⟩
  simpa only [Function.comp_def,afterCut,laterRaw,ite_eq_left (And.intro hc (le_refl (start i c)))] using
    ((measurable_pi_apply (i,c)).comp hm).mono hl le_rfl

theorem usual_future [IsProbabilityMeasure P] {Z : Ω → State} (hz : Measurable Z) (hi : Factors P Z)
    (t : ℝ≥0) : Indep (usual P (current hz) t) (aug P (futureGap Z t)) P := by
  let G := usual P (current hz) t
  let : MeasurableSpace Ω := m
  have hl (u : Ioi t) : G ≤ aug P (now Z u) := by
    unfold G usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le u.val (iInf_le_of_le u.property le_rfl)
  have hm : Antitone (fun u : Ioi t => later Z u) := fun _ _ h => later_anti Z h
  have hf (u : Ioi t) : Indep (later Z u) G P :=
    indep_of_indep_of_le (aug_indep (hi u.val)).symm (le_aug P _) (hl u)
  have hb (u : Ioi t) : later Z u ≤ m := ((after_cont u).measurable.comp hz).comap_le
  have he : Indep (futureGap Z t) G P :=
    indep_iSup_of_antitone hf hb ((usual P (current hz)).le t) hm
  exact indep_of_indep_of_le (aug_indep he.symm) (le_aug P G) le_rfl

structure RawRealization (P : Measure Ω) (F : Filtration ℝ≥0 m) (Z : Ω → State) : Prop where
  complete : F.IsComplete P
  right : F.IsRightContinuous
  factors : Factors P Z
  visible : ∀ t, seen (Prod.fst ∘ Z) t ≤ F t
  restriction : ∀ t, Measurable[F t] (fun ω => kept t (Z ω).1)
  adapted : ∀ i (c : Node), 2 ≤ c.1 → Measurable[F (stop i c)] (fun ω => (Z ω).2 (address i c))
  future : ∀ t, Indep (F t) (aug P (futureGap Z t)) P
  predictable : Paths.PredictableField F.predictable (display (Prod.fst ∘ Z))
  localField : LocalField P (display (Prod.fst ∘ Z))
  exactPath : path (display (Prod.fst ∘ Z)) = Prod.fst ∘ Z

theorem realize [IsProbabilityMeasure P] {Z : Ω → State} (hz : Measurable Z) (hi : Factors P Z) :
    RawRealization P (usual P (current hz)) Z := by
  have h := le_usual (P:=P) (current hz)
  have hf : pastFilter (show Measurable (Prod.fst ∘ Z) from hz.fst) ≤ usual P (current hz) :=
    fun t => (seen_now Z t).trans (h t)
  exact ⟨inferInstance,inferInstance,hi,hf,fun t => (now_kept hz t).mono (h t) le_rfl,
    fun i c hc => (raw_known (Z:=Z) i hc).mono (h _) le_rfl,usual_future hz hi,
    display_pred hf,display_local hf,path_display hf⟩

abbrev Samples (ν : ProbabilityMeasure State) := NullMeasurableSpace State (ν : Measure State)
abbrev sampleLaw (ν : ProbabilityMeasure State) : Measure (Samples ν) := (ν : Measure State).completion
def sampleState (ν : ProbabilityMeasure State) (z : Samples ν) : State := z

instance sampleProb (ν : ProbabilityMeasure State) : IsProbabilityMeasure (sampleLaw ν) :=
  ⟨measure_univ (μ:=(ν : Measure State))⟩

theorem sample_meas (ν : ProbabilityMeasure State) : Measurable (sampleState ν) :=
  (measurable_id.nullMeasurable (μ:=(ν : Measure State))).measurable'

theorem sample_map (ν : ProbabilityMeasure State) : (sampleLaw ν).map (sampleState ν) = ν := by
  ext s hs
  rw [Measure.map_apply (sample_meas ν) hs]
  rfl

theorem sample_factors {ν : ProbabilityMeasure State} (hi : Factors (ν : Measure State) id) :
    Factors (sampleLaw ν) (sampleState ν) := by
  intro t
  rw [Indep_iff]
  exact (Indep_iff _ _ _).mp (hi t)

end SHEClosed.Actual.Tight
