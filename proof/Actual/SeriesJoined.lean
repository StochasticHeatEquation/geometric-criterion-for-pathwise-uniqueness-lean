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
variable [IsProbabilityMeasure P] {Q : Measure (Ω × Bundle I)} [IsProbabilityMeasure Q]

abbrev Enlarged (Q : Measure (Ω × Bundle I)) := NullMeasurableSpace (Ω × Bundle I) Q
abbrev enlarged (Q : Measure (Ω × Bundle I)) : Measure (Enlarged Q) := Q.completion
def old (Q : Measure (Ω × Bundle I)) (z : Enlarged Q) : Ω := z.1
def newState (Q : Measure (Ω × Bundle I)) (z : Enlarged Q) : Bundle I := z.2

instance enlarged_prob : IsProbabilityMeasure (enlarged Q) :=
  ⟨measure_univ (μ:=Q)⟩

omit [IsProbabilityMeasure Q] in
omit [Countable I] in
theorem meas_old (Q : Measure (Ω × Bundle I)) : Measurable (old Q) :=
  (measurable_fst.nullMeasurable (μ:=Q)).measurable'

omit [IsProbabilityMeasure Q] in
omit [Countable I] in
theorem meas_newState (Q : Measure (Ω × Bundle I)) : Measurable (newState Q) :=
  (measurable_snd.nullMeasurable (μ:=Q)).measurable'

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
omit [Countable I] in
theorem keeps (hq : Q.map Prod.fst = P) : MeasurePreserving (old Q) (enlarged Q) P := by
  refine ⟨meas_old Q,?_⟩
  ext s hs
  rw [Measure.map_apply (meas_old Q) hs,← hq,Measure.map_apply measurable_fst hs]
  rfl

def united (Q : Measure (Ω × Bundle I)) (F : Filtration ℝ≥0 m) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Enlarged Q)) where
  seq t := (F t).comap (old Q) ⊔ jointPast (newState Q) t
  mono' _ _ h := sup_le_sup (MeasurableSpace.comap_mono (F.mono h)) (past_mono _ h)
  le' t := sup_le ((MeasurableSpace.comap_mono (F.le t)).trans (meas_old Q).comap_le)
    ((past_cont t).measurable.comp (meas_newState Q)).comap_le

abbrev jointFiltration (Q : Measure (Ω × Bundle I)) (F : Filtration ℝ≥0 m) :=
  usual (enlarged Q) (united Q F)

omit [IsProbabilityMeasure Q] in
theorem embed_old (Q : Measure (Ω × Bundle I)) (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    (F t).comap (old Q) ≤ jointFiltration Q F t :=
  le_trans le_sup_left (le_usual (P:=enlarged Q) (united Q F) t)

omit [IsProbabilityMeasure Q] in
theorem all_visible (i : I) (Q : Measure (Ω × Bundle I)) (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    seen (Prod.fst ∘ coord i ∘ newState Q) t ≤ jointFiltration Q F t :=
  ((seen_now (coord i ∘ newState Q) t).trans (single_le _ t i)).trans (le_trans le_sup_right (le_usual (P:=enlarged Q) (united Q F) t))

variable {X : ℕ → Ω → Bundle I} (D : MarkedPRM δ P F)
    (hq : Q.map Prod.fst = P) (hr : Relative P X Q)
    (hx : ∀ t n, Measurable[F t] (past t ∘ X n))

include hq hr hx in
theorem united_indep (t : ℝ≥0) :
    Indep (united Q F t) ((futureCounts D.count t).comap (old Q)) (enlarged Q) := by
  have hi := rel_indep (F.le t) (future_le D t) (D.future t) hr hq (past_cont t) (hx t)
  rw [Indep_iff] at hi ⊢
  exact hi

include hq hr hx in
def common_driver : MarkedPRM δ (enlarged Q) (jointFiltration Q F) :=
  pull_driver D (keeps hq) (embed_old Q F)
    (right_future D (keeps hq) (united_indep D hq hr hx))

end SHEClosed.Actual.Tight.Series
