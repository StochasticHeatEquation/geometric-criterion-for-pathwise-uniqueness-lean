import Unified.Theory12.GridStopRule
import Mathlib.Probability.CondVar

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

def SquareRule (P : Measure Ω) (F : Filtration ℝ≥0 m) : Prop :=
  ∀ {X : ℝ≥0 → Ω → ℝ}, Martingale X F P → (∀ t, MemLp (X t) 2 P) →
    Submartingale (fun t ω => X t ω ^ 2) F P

/-- Conditional variance provides the same square submartingale interface
on the pinned Foundation without additional Walsh modules. -/
theorem square_rule (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :
    SquareRule P F := by
  intro X hm hx
  refine ⟨fun t => ((hm.1 t).measurable.pow_const 2).stronglyMeasurable,
    ?_,fun t => (hx t).integrable_sq⟩
  intro s t hst
  have hv : 0 ≤ᵐ[P] condVar (F s) (X t) P :=
    condExp_nonneg (ae_of_all P fun ω => sq_nonneg _)
  filter_upwards [hm.2 hst,condVar_ae_eq_condExp_sq_sub_sq_condExp (F.le s) (hx t),hv]
    with ω he ha hb
  rw [ha] at hb
  change 0 ≤ P[X t ^ 2 | F s] ω - P[X t | F s] ω ^ 2 at hb
  rw [he] at hb
  exact sub_nonneg.mp hb

end Unified.Theory12
