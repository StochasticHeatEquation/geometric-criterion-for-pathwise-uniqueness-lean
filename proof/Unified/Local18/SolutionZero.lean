import Unified.Local18.RestartZero

/-! Original filtered solutions, including random starts via WhiteStart
and JumpStart. The delay-law version is used only for positive lag.
The all-time statement is for each fixed finite stopping time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {u : Paths.Field Ω} {X : Paths.Process Ω}
    {α γ : ℝ} {ξ : Ω → FM} {μ : FM} {τ : Ω → ℝ≥0}

variable [F.IsRightContinuous] {W : WhiteNoise P F} {b : Stable.Index}
    {D : Stable.MarkedPRM b P F}

theorem white_delay_zero (h : WhiteStart W γ ξ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, X (τ ω) ω = 0 → delayLaw X t P hτ ω = Measure.dirac 0 := by
  filter_upwards [h.delay_kernel hτ ht] with ω hw hz
  rw [hw,show state τ X ω = 0 from hz]
  exact ZeroState.whiteStateZero W h.1.admissible t

theorem jump_delay_zero (h : JumpStart D γ ξ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, X (τ ω) ω = 0 → delayLaw X t P hτ ω = Measure.dirac 0 := by
  filter_upwards [h.delay_kernel hτ ht] with ω hw hz
  rw [hw,show state τ X ω = 0 from hz]
  exact ZeroState.jumpStateZero D h.1.admissible t

theorem white_fixed_zero (h : Gaussian.Solution W γ μ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, X (τ ω) ω = 0 → X (τ ω+t) ω = 0 :=
  zero_fixed_lag (white_transition h t) (white_start_iff.mp h).2.1.paths
    (ZeroState.whiteStateZero W h.admissible t) hτ

theorem jump_fixed_zero (h : Stable.LocalSolution D γ μ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, X (τ ω) ω = 0 → X (τ ω+t) ω = 0 :=
  zero_fixed_lag (jump_transition h t) (jump_start_iff.mp h).2.1.paths
    (ZeroState.jumpStateZero D h.admissible t) hτ

theorem white_start_absorbed (h : WhiteStart W γ ξ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, X (τ ω) ω = 0 → ∀ t : ℝ≥0, X (τ ω+t) ω = 0 :=
  zero_all_lags h.state_transition h.1.paths (ZeroState.whiteStateZero W h.1.admissible) hτ

theorem jump_start_absorbed (h : JumpStart D γ ξ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, X (τ ω) ω = 0 → ∀ t : ℝ≥0, X (τ ω+t) ω = 0 :=
  zero_all_lags h.state_transition h.1.paths (ZeroState.jumpStateZero D h.1.admissible) hτ

theorem white_zero_start (h : WhiteStart W γ ξ X u) :
    ∀ᵐ ω ∂P, ξ ω = 0 → ∀ t : ℝ≥0, X t ω = 0 := by
  have step := white_start_absorbed h (τ := fun _ => 0) (isStoppingTime_const F 0)
  filter_upwards [step,h.1.paths.initial] with ω hw hi hz t
  simpa only [zero_add] using hw (hi.trans hz) t

theorem jump_zero_start (h : JumpStart D γ ξ X u) :
    ∀ᵐ ω ∂P, ξ ω = 0 → ∀ t : ℝ≥0, X t ω = 0 := by
  have step := jump_start_absorbed h (τ := fun _ => 0) (isStoppingTime_const F 0)
  filter_upwards [step,h.1.paths.initial] with ω hw hi hz t
  simpa only [zero_add] using hw (hi.trans hz) t

theorem white_absorbed (h : Gaussian.Solution W γ μ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, X (τ ω) ω = 0 → ∀ s ≥ τ ω, X s ω = 0 := by
  filter_upwards [white_start_absorbed (white_start_iff.mp h).2 hτ] with ω hw hz s hs
  simpa only [add_tsub_cancel_of_le hs] using hw hz (s-τ ω)

theorem jump_absorbed (h : Stable.LocalSolution D γ μ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, X (τ ω) ω = 0 → ∀ s ≥ τ ω, X s ω = 0 := by
  filter_upwards [jump_start_absorbed (jump_start_iff.mp h).2 hτ] with ω hw hz s hs
  simpa only [add_tsub_cancel_of_le hs] using hw hz (s-τ ω)

end Unified.Local18
