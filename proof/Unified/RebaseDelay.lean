import Unified.RebaseMoment

/-! Actual delayed-state kernels, conditional on the full stopped past.
The kernel may depend on the solution and the full history. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {γ : ℝ} {b : Index} {W : WhiteNoise P F} {N : MarkedPRM b P F}
    {ξ η : Ω → FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {B : Set Ω} {S : Type*} [MeasurableSpace S] {Z : Ω → S}

variable {t : ℝ≥0} {μ : FiniteMeasure ℝ}

/-- The measured state is recovered exactly from a conditional law.
The order of the quantifiers keeps the bounds uniform over stopping times. -/
def DelayEstimate (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (t : ℝ≥0) : Prop :=
  ∀ L n : ℕ, ∃ (ζ : ℝ) (R : ℝ≥0), 0 < ζ ∧
    ∀ {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))),
      (∀ ω, delayLaw X t P hτ ω regularMeasures = 1) ∧
      (∀ B : Set Ω, MeasurableSet[hτ.measurableSpace] B →
        (P.restrict B).map (path τ X t) = (P.restrict B).bind (delayLaw X t P hτ)) ∧
      (∀ᵐ ω ∂P, (X (τ ω) ω).mass ≤ (L:ℝ≥0) →
        (∫⁻ ν, sizeAt n ζ ν ∂delayLaw X t P hτ ω) ≤ R)

theorem WhiteStart.delay_estimate (h : WhiteStart W γ ξ X u) (ht : 0 < t) :
    DelayEstimate P F X t := by
  intro L n
  obtain ⟨ζ,R,hζ,hr⟩ := h.stopped_holder ht L n
  refine ⟨ζ,R,hζ,?_⟩
  intro τ hτ
  have hf := (h.restart hτ).2
  exact ⟨fun ω => delayLaw_regular hτ ω,fun _ => delayLaw_restrict hτ h.1.paths hf ht,
    hr.delayLaw_bound hτ h.1.paths hf ht⟩

theorem JumpStart.delay_estimate (h : JumpStart N γ ξ X u) (ht : 0 < t) :
    DelayEstimate P F X t := by
  intro L n
  obtain ⟨ζ,R,hζ,hr⟩ := h.stopped_holder ht L n
  refine ⟨ζ,R,hζ,?_⟩
  intro τ hτ
  have hf := (h.restart hτ).2
  exact ⟨fun ω => delayLaw_regular hτ ω,fun _ => delayLaw_restrict hτ h.1.paths hf ht,
    hr.delayLaw_bound hτ h.1.paths hf ht⟩

theorem white_delay_estimate (h : Gaussian.Solution W γ μ X u) (ht : 0 < t) :
    DelayEstimate P F X t :=
  (white_start_iff.mp h).2.delay_estimate ht

theorem jump_delay_estimate (h : Stable.LocalSolution N γ μ X u) (ht : 0 < t) :
    DelayEstimate P F X t :=
  (jump_start_iff.mp h).2.delay_estimate ht

end Unified.Shift
