import Unified.ResolveUniversal
import Unified.ResolveEqual

/-! State-only transition laws for the two original driver classes.
Each kernel is chosen for the entire sample-space universe, before any
solution, filtration, stopping time or initial measure. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology ENNReal NNReal
noncomputable section
namespace Unified.Shift
open Resolve Stable
universe v

variable {γ : ℝ} {b : Index}

theorem white_marginal_exists (hγ : 1/2 ≤ γ ∧ γ < 1) (t : ℝ≥0) :
    ∃ K : Kernel State State, IsMarkovKernel K ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω], WhiteMarginal Ω γ t K := by
  obtain ⟨K,hK,h⟩ := universal.{v} (Resolve.white γ hγ) t
  refine ⟨K,hK,?_⟩
  intro Ω _ P _ F _ _ W ξ X u hs
  exact h (white_family hs)

theorem jump_marginal_exists (hγ : 1/b.val ≤ γ ∧ γ < 1) (t : ℝ≥0) :
    ∃ K : Kernel State State, IsMarkovKernel K ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω], JumpMarginal Ω b γ t K := by
  obtain ⟨K,hK,h⟩ := universal.{v} (jump b γ hγ) t
  refine ⟨K,hK,?_⟩
  intro Ω _ P _ F _ _ N ξ X u hs
  exact h (jump_family hs)

def whiteKernel (hγ : 1/2 ≤ γ ∧ γ < 1) (t : ℝ≥0) : Kernel State State :=
  (white_marginal_exists.{v} hγ t).choose

def jumpKernel (hγ : 1/b.val ≤ γ ∧ γ < 1) (t : ℝ≥0) : Kernel State State :=
  (jump_marginal_exists.{v} hγ t).choose

instance whiteKernel_markov (hγ : 1/2 ≤ γ ∧ γ < 1) (t : ℝ≥0) :
    IsMarkovKernel (whiteKernel.{v} hγ t) :=
  (white_marginal_exists.{v} hγ t).choose_spec.1

instance jumpKernel_markov (hγ : 1/b.val ≤ γ ∧ γ < 1) (t : ℝ≥0) :
    IsMarkovKernel (jumpKernel.{v} (b:=b) hγ t) :=
  (jump_marginal_exists.{v} hγ t).choose_spec.1

theorem white_marginal (hγ : 1/2 ≤ γ ∧ γ < 1) (t : ℝ≥0)
    (Ω : Type v) [MeasurableSpace Ω] : WhiteMarginal Ω γ t (whiteKernel.{v} hγ t) :=
  (white_marginal_exists.{v} hγ t).choose_spec.2 Ω

theorem jump_marginal (hγ : 1/b.val ≤ γ ∧ γ < 1) (t : ℝ≥0)
    (Ω : Type v) [MeasurableSpace Ω] : JumpMarginal Ω b γ t (jumpKernel.{v} hγ t) :=
  (jump_marginal_exists.{v} hγ t).choose_spec.2 Ω

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {X : Paths.Process Ω} {ξ : Ω → State} {μ : State}
    {W : WhiteNoise P F} {N : MarkedPRM b P F} {τ : Ω → ℝ≥0} {t : ℝ≥0}

theorem WhiteStart.state_transition (h : WhiteStart W γ ξ X u) (t : ℝ≥0) :
    Transition P F X t (whiteKernel.{v} h.1.admissible t) :=
  h.transition (white_marginal h.1.admissible t Ω)

theorem JumpStart.state_transition (h : JumpStart N γ ξ X u) (t : ℝ≥0) :
    Transition P F X t (jumpKernel.{v} (b:=b) h.1.admissible t) :=
  h.transition (jump_marginal (b:=b) h.1.admissible t Ω)

theorem WhiteStart.delay_kernel (h : WhiteStart W γ ξ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (ht : 0 < t) :
    ∀ᵐ ω ∂P, delayLaw X t P hτ ω = whiteKernel.{v} h.1.admissible t (state τ X ω) :=
  h.identify_delay hτ ht (white_marginal h.1.admissible t Ω)

theorem JumpStart.delay_kernel (h : JumpStart N γ ξ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (ht : 0 < t) :
    ∀ᵐ ω ∂P, delayLaw X t P hτ ω = jumpKernel.{v} (b:=b) h.1.admissible t (state τ X ω) :=
  h.identify_delay hτ ht (jump_marginal (b:=b) h.1.admissible t Ω)

theorem white_transition (h : Gaussian.Solution W γ μ X u) (t : ℝ≥0) :
    Transition P F X t (whiteKernel.{v} h.admissible t) :=
  (white_start_iff.mp h).2.state_transition t

theorem jump_transition (h : Stable.LocalSolution N γ μ X u) (t : ℝ≥0) :
    Transition P F X t (jumpKernel.{v} (b:=b) h.admissible t) :=
  (jump_start_iff.mp h).2.state_transition t

end Unified.Shift
#print axioms Unified.Shift.white_marginal_exists
#print axioms Unified.Shift.jump_marginal_exists
#print axioms Unified.Shift.white_transition
#print axioms Unified.Shift.jump_transition
