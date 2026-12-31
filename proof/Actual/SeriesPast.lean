import Actual.SeriesSpace
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]

variable {Z : Ω → Bundle I}

def fieldFilter (hz : Measurable Z) : Filtration ℝ≥0 m where
  seq := jointPast Z
  mono' := past_mono _
  le' t := ((past_cont t).measurable.comp hz).comap_le

def JointFactors (P : Measure Ω) (Z : Ω → Bundle I) :=
  ∀ (i : I) (t : ℝ≥0), Indep (jointPast Z t) (later (coord i ∘ Z) t) P

theorem usual_indep [P.IsComplete] [IsProbabilityMeasure P] (hz : Measurable Z)
    (hi : JointFactors P Z) (i : I) (t : ℝ≥0) :
    Indep (usual P (fieldFilter hz) t) (aug P (futureGap (coord i ∘ Z) t)) P := by
  let G := usual P (fieldFilter hz) t
  let : MeasurableSpace Ω := m
  let H := fun u : Ioi t => later (coord i ∘ Z) u
  have hl (u : Ioi t) : G ≤ aug P (jointPast Z u) := by
    unfold G usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le u.val (iInf_le_of_le u.property le_rfl)
  have hm : Antitone H := fun _ _ h => later_anti _ h
  have hf (u : Ioi t) : Indep (H u) G P :=
    indep_of_indep_of_le (aug_indep (hi i u.val)).symm (le_aug P _) (hl u)
  have hb (u : Ioi t) : H u ≤ m :=
    ((after_cont u).measurable.comp ((coord_cont i).measurable.comp hz)).comap_le
  have he := indep_iSup_of_antitone hf hb ((usual P (fieldFilter hz)).le t) hm
  exact indep_of_indep_of_le (aug_indep he.symm) (le_aug P G) le_rfl

theorem common_realization [P.IsComplete] [IsProbabilityMeasure P] (hz : Measurable Z)
    (hi : JointFactors P Z) (i : I) :
    RawRealization P (usual P (fieldFilter hz)) (coord i ∘ Z) := by
  have h := le_usual (P:=P) (fieldFilter hz)
  have hm := (coord_cont i).measurable.comp hz
  have hh (t) : now (coord i ∘ Z) t ≤ usual P (fieldFilter hz) t :=
    (single_le Z t i).trans (h t)
  have hf : pastFilter hm.fst ≤ usual P (fieldFilter hz) :=
    fun t => (seen_now (coord i ∘ Z) t).trans (hh t)
  exact ⟨inferInstance,inferInstance,fun t => indep_of_indep_of_le (hi i t) (single_le Z t i) le_rfl,
    hf,fun t => (now_kept hm t).mono (hh t) le_rfl,
    fun j c hc => (raw_known (Z:=coord i ∘ Z) j hc).mono (hh _) le_rfl,usual_indep hz hi i,
    display_pred hf,display_local hf,path_display hf⟩

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {j : ℕ → ℕ} {C : ℝ≥0∞}
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (L : ∀ n, Layer δ (j n))
    (M : I → FiniteMeasure ℝ) (b : Scheme a) (hp : ∀ n, 0 < j n) (h : Admissible a γ)
local notation "Uₙ" => (fun n => pack (D n) (L n) M b (hp n) h.range)

omit [∀ n, (Fn n).IsRightContinuous] in
theorem series_factor [IsProbabilityMeasure P] (law : TendstoInDistribution Uₙ atTop Z Pn P) :
    JointFactors P Z := by
  intro j t
  apply pass_factor (past_cont t) ((after_cont t).comp (coord_cont j)) law
  intro n
  have hf : Measurable[aug (Pn n) (futureCounts (D n).count t)] (afterCut t ∘ coord j ∘ Uₙ n) := by
    apply @Measurable.of_eval (Ωn n) Obs (fun _ => ℝ) (aug (Pn n) (futureCounts (D n).count t)) _
    rintro ⟨i,c⟩
    by_cases hz : 2 ≤ c.1 ∧ t ≤ start i c
    · simp only [Function.comp,afterCut,coord,pack,laterRaw,ite_eq_left hz]
      exact future_cell (D n) (L n) i hz.1 hz.2
    simp only [Function.comp,afterCut,laterRaw,ite_eq_right hz]
    exact measurable_const
  exact indep_of_indep_of_le (aug_indep ((D n).future t))
    ((pack_past D L M b hp h t n).comap_le.trans (le_aug (Pn n) (Fn n t))) hf.comap_le

end SHEClosed.Actual.Tight.Series
