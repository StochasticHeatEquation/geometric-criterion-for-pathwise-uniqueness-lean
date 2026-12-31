import DS5Accepted
import DS5Diagonal

/-! The actual left-density reader is predictable for a random past input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified
open Unified.Local16 Strong
open SHEUnified.Group22.PathReader (leftDensity predictable)
open scoped NNReal ENNReal
namespace DS5.Accepted
set_option maxHeartbeats 650000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P]
  {E : Type} [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
  {Z : Ω → E} {f : Reader E} {g : Ω → FiniteMeasure ℝ}

theorem adapted_random (hf : Measurable f) (mg : Measurable[F 0] g)
    (mz : Measurable Z) (hi : Indep (F 0) (MeasurableSpace.comap Z inferInstance) P)
    (hd : ∀ x, Adapted F (evaluate f (fun _ => x) Z)) :
    Adapted F (evaluate f g Z) := by
  intro t S hs
  have mh : Measurable (fun p => (f p).val t) :=
    (measurable_pi_apply t).comp (measurable_subtypeVal.comp hf)
  exact Diagonal.diagonal_set (t:=t) mg mz hi (mh hs) (fun x => hd x t hs)

theorem predictable_random (hf : Measurable f) (mg : Measurable[F 0] g)
    (mz : Measurable Z) (hi : Indep (F 0) (MeasurableSpace.comap Z inferInstance) P)
    (hd : ∀ x, Adapted F (evaluate f (fun _ => x) Z)) :
    Paths.PredictableField F.predictable (Freeze.rule (read f) g Z) := by
  rw [read_eq]
  exact predictable (adapted_random hf mg mz hi hd)

#print axioms adapted_random
#print axioms predictable_random
end DS5.Accepted
