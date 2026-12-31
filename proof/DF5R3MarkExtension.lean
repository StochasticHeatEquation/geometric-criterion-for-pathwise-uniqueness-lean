import DF5R3MarkMix

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

open Unified.Stable
namespace Lifting
open SHEUnified.Group11.Fibre.Mark

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

variable [IsProbabilityMeasure P] {Q : Measure (Ω × Duo)} [IsProbabilityMeasure Q]

abbrev Extension₂ (Q : Measure (Ω × Duo)) := NullMeasurableSpace (Ω × Duo) Q
abbrev extended₂ (Q : Measure (Ω × Duo)) : Measure (Extension₂ Q) := Q.completion
def outcome₂ (Q : Measure (Ω × Duo)) (z : Extension₂ Q) : Ω := z.1
def added₂ (Q : Measure (Ω × Duo)) (z : Extension₂ Q) : Duo := z.2

instance extended_prob : IsProbabilityMeasure (extended₂ Q) :=
  ⟨measure_univ (μ:=Q)⟩

omit [IsProbabilityMeasure Q] in
theorem meas_outcome₂ (Q : Measure (Ω × Duo)) : Measurable (outcome₂ Q) :=
  (measurable_fst.nullMeasurable (μ:=Q)).measurable'

omit [IsProbabilityMeasure Q] in
theorem meas_added₂ (Q : Measure (Ω × Duo)) : Measurable (added₂ Q) :=
  (measurable_snd.nullMeasurable (μ:=Q)).measurable'

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem preserves₂ (hq : Q.map Prod.fst = P) : MeasurePreserving (outcome₂ Q) (extended₂ Q) P := by
  refine ⟨meas_outcome₂ Q,?_⟩
  ext s hs
  rw [Measure.map_apply (meas_outcome₂ Q) hs,← hq,Measure.map_apply measurable_fst hs]
  rfl

def combined₂ (Q : Measure (Ω × Duo)) (F : Filtration ℝ≥0 m) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Extension₂ Q)) where
  seq t := (F t).comap (outcome₂ Q) ⊔ now₂ (added₂ Q) t
  mono' _ _ h := sup_le_sup (MeasurableSpace.comap_mono (F.mono h)) (now₂_mono _ h)
  le' t := sup_le ((MeasurableSpace.comap_mono (F.le t)).trans (meas_outcome₂ Q).comap_le)
    (now₂_le (meas_added₂ Q) t)

abbrev joined₂ (Q : Measure (Ω × Duo)) (F : Filtration ℝ≥0 m) :=
  usual (extended₂ Q) (combined₂ Q F)

omit [IsProbabilityMeasure Q] in
theorem embed_past₂ (Q : Measure (Ω × Duo)) (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    (F t).comap (outcome₂ Q) ≤ joined₂ Q F t :=
  le_trans le_sup_left (le_usual (P:=extended₂ Q) (combined₂ Q F) t)

omit [IsProbabilityMeasure Q] in
theorem added_both (Q : Measure (Ω × Duo)) (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    now₂ (added₂ Q) t ≤ joined₂ Q F t :=
  le_trans le_sup_right (le_usual (P:=extended₂ Q) (combined₂ Q F) t)

@[instance_reducible] def plain₂ (F : Filtration ℝ≥0 m) (t : ℝ≥0) :=
  (F t).comap (Prod.fst : Ω × Duo → Ω) ⊔ now₂ Prod.snd t

theorem plain₂_le (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    plain₂ F t ≤ (inferInstance : MeasurableSpace (Ω × Duo)) :=
  sup_le ((MeasurableSpace.comap_mono (F.le t)).trans measurable_fst.comap_le)
    (now₂_le measurable_snd t)

end Lifting

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.Lifting.preserves₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.preserves₂
#check @SHEUnified.Group11.Fibre.DF5.Lifting.embed_past₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.embed_past₂
#check @SHEUnified.Group11.Fibre.DF5.Lifting.added_both
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.added_both
#check @SHEUnified.Group11.Fibre.DF5.Lifting.plain₂_le
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.plain₂_le
