import Unified.HolderRestart

/-! No input moment bound or uniqueness in law is required. -/
open MeasureTheory Set SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified
open Shift Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {μ : FiniteMeasure ℝ} {γ : ℝ} {t : ℝ≥0}
    {W : WhiteNoise P F} {b : Index} {N : MarkedPRM b P F}

theorem Shift.WhiteStart.stopped_holder (h : WhiteStart W γ ξ X u)
    (ht : 0 < t) (L n : ℕ) :
    ∃ ζ R, 0 < ζ ∧ StoppedHolder P F X t L n ζ R := by
  obtain ⟨ζ,R,hζ,hr⟩ := white_holder_uniform P h.1.admissible ht L n
  exact ⟨ζ,R,hζ,hr h⟩

theorem Shift.JumpStart.stopped_holder (h : JumpStart N γ ξ X u)
    (ht : 0 < t) (L n : ℕ) :
    ∃ ζ R, 0 < ζ ∧ StoppedHolder P F X t L n ζ R := by
  obtain ⟨ζ,R,hζ,hr⟩ := jump_holder_uniform (b:=b) P h.1.admissible ht L n
  exact ⟨ζ,R,hζ,hr h⟩

theorem Shift.WhiteStart.conditional_holder (h : WhiteStart W γ ξ X u) (ht : 0 < t) :
    ConditionalHolder P F X t :=
  conditional_of_stopped (h.stopped_holder ht)

theorem Shift.JumpStart.conditional_holder (h : JumpStart N γ ξ X u) (ht : 0 < t) :
    ConditionalHolder P F X t :=
  conditional_of_stopped (h.stopped_holder ht)

theorem Gaussian.Solution.conditional_holder (h : Gaussian.Solution W γ μ X u) (ht : 0 < t) :
    ConditionalHolder P F X t :=
  (white_start_iff.mp h).2.conditional_holder ht

theorem Stable.LocalSolution.conditional_holder (h : LocalSolution N γ μ X u) (ht : 0 < t) :
    ConditionalHolder P F X t :=
  (jump_start_iff.mp h).2.conditional_holder ht

theorem Gaussian.Solution.conditional_compact (h : Gaussian.Solution W γ μ X u) (ht : 0 < t) :
    ConditionalCompact P F X t :=
  conditionalCompact_of_holder h.paths.adapted h.paths.fixed ht (h.conditional_holder ht)

theorem Stable.LocalSolution.conditional_compact (h : LocalSolution N γ μ X u) (ht : 0 < t) :
    ConditionalCompact P F X t :=
  conditionalCompact_of_holder h.paths.adapted h.paths.fixed ht (h.conditional_holder ht)

end Unified
