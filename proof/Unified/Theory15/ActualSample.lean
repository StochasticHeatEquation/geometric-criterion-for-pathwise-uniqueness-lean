import Unified.Theory15.Calendar
import Unified.Theory15.Products

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {τ : Ω → ℝ≥0}
  {K : ℝ≥0 → Kernel State State} [∀ t, IsMarkovKernel (K t)]
  {n : ℕ} {B : Set Ω}

variable [F.IsComplete P] [F.IsRightContinuous] {u : Paths.Field Ω} {ξ : Ω → State}
  {μ : State} {γ : ℝ} {b : Index} {W : WhiteNoise P F} {N : MarkedPRM b P F}

theorem white_sample (h : WhiteStart W γ ξ X u)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (d : Fin n → ℝ≥0) :
    StoppedSample P X (whiteKernel.{v} h.1.admissible) stop d :=
  stopped_sample h.1.paths h.state_transition stop d

theorem jump_sample (h : JumpStart N γ ξ X u)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (d : Fin n → ℝ≥0) :
    StoppedSample P X (jumpKernel.{v} (b:=b) h.1.admissible) stop d :=
  stopped_sample h.1.paths h.state_transition stop d

theorem gaussian_sample (h : Gaussian.Solution W γ μ X u)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (d : Fin n → ℝ≥0) :
    StoppedSample P X (whiteKernel.{v} h.admissible) stop d :=
  stopped_sample (white_start_iff.mp h).2.1.paths (white_transition h) stop d

theorem stable_sample (h : Stable.LocalSolution N γ μ X u)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (d : Fin n → ℝ≥0) :
    StoppedSample P X (jumpKernel.{v} (b:=b) h.admissible) stop d :=
  stopped_sample (jump_start_iff.mp h).2.1.paths (jump_transition h) stop d

/-- The time offsets may be in any order. No spatial regularity is
assumed of the initial finite measure or the stopped state. -/
theorem white_joint (h : WhiteStart W γ ξ X u)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (t : Fin n → ℝ≥0) (hb : MeasurableSet[stop.measurableSpace] B) :
    (P.restrict B).map (fun w i => X (τ w + t i) w) =
      calendarKernel (whiteKernel.{v} h.1.admissible) t ∘ₘ
        (P.restrict B).map (Shift.state τ X) :=
  (white_sample h stop (orderedGaps t)).calendar hb

theorem jump_joint (h : JumpStart N γ ξ X u)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (t : Fin n → ℝ≥0) (hb : MeasurableSet[stop.measurableSpace] B) :
    (P.restrict B).map (fun w i => X (τ w + t i) w) =
      calendarKernel (jumpKernel.{v} (b:=b) h.1.admissible) t ∘ₘ
        (P.restrict B).map (Shift.state τ X) :=
  (jump_sample h stop (orderedGaps t)).calendar hb

end Unified.Theory15
