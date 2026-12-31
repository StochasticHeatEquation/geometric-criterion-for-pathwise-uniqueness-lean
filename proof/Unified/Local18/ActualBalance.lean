import Unified.Local18.CutBalance

/-! The fixed-cut identities for the two actual equations. No regularity
of the initial distribution beyond being a finite measure is imposed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

variable [F.IsComplete P] [F.IsRightContinuous] {γ l : ℝ} {t : ℝ≥0} {B : Set Ω}

theorem white_window_expectation {W : WhiteNoise P F} (h : Gaussian.Solution W γ μ X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) (ht : (t:ℝ) ≤ stepTime n/2)
    (hb : MeasurableSet[F (stepIndex n 0)] B) :
    (∫ ω in B, windowExp X a b R n l t ω ∂P) = (∫ ω in B, windowExp X a b R n l 0 ω ∂P) +
      l^2 * ∫ ω in B, (windowDrift X u a b R 2 (2*γ) n l t ω).toReal ∂P := by
  rw [← Real.rpow_two]
  exact window_expectation (white_evolution (white_start_iff.mp h).2) a b R n hl ht hb

theorem jump_window_expectation {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (h : Stable.LocalSolution D γ μ X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) (ht : (t:ℝ) ≤ stepTime n/2)
    (hb : MeasurableSet[F (stepIndex n 0)] B) :
    (∫ ω in B, windowExp X a b R n l t ω ∂P) = (∫ ω in B, windowExp X a b R n l 0 ω ∂P) +
      l^α.val * ∫ ω in B, (windowDrift X u a b R α.val (α.val*γ) n l t ω).toReal ∂P :=
  window_expectation (jump_evolution (jump_start_iff.mp h).2) a b R n hl ht hb

end Unified.Local18
