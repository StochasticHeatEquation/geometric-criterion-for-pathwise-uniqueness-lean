import Actual.EventFactor
import Actual.LiftDriver
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] {Q : Measure (Ω × State)} [IsProbabilityMeasure Q]

abbrev Extension (Q : Measure (Ω × State)) := NullMeasurableSpace (Ω × State) Q
abbrev extended (Q : Measure (Ω × State)) : Measure (Extension Q) := Q.completion
def outcome (Q : Measure (Ω × State)) (z : Extension Q) : Ω := z.1
def added (Q : Measure (Ω × State)) (z : Extension Q) : State := z.2

instance extended_prob : IsProbabilityMeasure (extended Q) :=
  ⟨measure_univ (μ:=Q)⟩

omit [IsProbabilityMeasure Q] in
theorem meas_outcome (Q : Measure (Ω × State)) : Measurable (outcome Q) :=
  (measurable_fst.nullMeasurable (μ:=Q)).measurable'

omit [IsProbabilityMeasure Q] in
theorem meas_added (Q : Measure (Ω × State)) : Measurable (added Q) :=
  (measurable_snd.nullMeasurable (μ:=Q)).measurable'

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem preserves (hq : Q.map Prod.fst = P) : MeasurePreserving (outcome Q) (extended Q) P := by
  refine ⟨meas_outcome Q,?_⟩
  ext s hs
  rw [Measure.map_apply (meas_outcome Q) hs,← hq,Measure.map_apply measurable_fst hs]
  rfl

def combined (Q : Measure (Ω × State)) (F : Filtration ℝ≥0 m) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Extension Q)) where
  seq t := (F t).comap (outcome Q) ⊔ now (added Q) t
  mono' _ _ h := sup_le_sup (MeasurableSpace.comap_mono (F.mono h)) (now_mono _ h)
  le' t := sup_le ((MeasurableSpace.comap_mono (F.le t)).trans (meas_outcome Q).comap_le)
    ((before_cont t).measurable.comp (meas_added Q)).comap_le

abbrev joined (Q : Measure (Ω × State)) (F : Filtration ℝ≥0 m) :=
  usual (extended Q) (combined Q F)

omit [IsProbabilityMeasure Q] in
theorem embed_past (Q : Measure (Ω × State)) (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    (F t).comap (outcome Q) ≤ joined Q F t :=
  le_trans le_sup_left (le_usual (P:=extended Q) (combined Q F) t)

omit [IsProbabilityMeasure Q] in
theorem added_past (Q : Measure (Ω × State)) (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    seen (Prod.fst ∘ added Q) t ≤ joined Q F t :=
  (seen_now _ t).trans (le_trans le_sup_right (le_usual (P:=extended Q) (combined Q F) t))

variable {X : ℕ → Ω → State} (D : MarkedPRM δ P F)
    (hq : Q.map Prod.fst = P) (hr : Relative P X Q)
    (hx : ∀ t n, Measurable[F t] (before t ∘ X n))

include hq hr hx in
theorem combined_indep (t : ℝ≥0) :
    Indep (combined Q F t) ((futureCounts D.count t).comap (outcome Q)) (extended Q) := by
  have hi := rel_indep (F.le t) (future_le D t) (D.future t) hr hq (before_cont t) (hx t)
  rw [Indep_iff] at hi ⊢
  exact hi

include hq hr hx in
def marked_extension : MarkedPRM δ (extended Q) (joined Q F) :=
  pull_driver D (preserves hq) (embed_past Q F)
    (right_future D (preserves hq) (combined_indep D hq hr hx))

end SHEClosed.Actual.Tight
