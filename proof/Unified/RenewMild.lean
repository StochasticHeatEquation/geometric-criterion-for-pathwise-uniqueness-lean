import Unified.RenewTesting
import Unified.RenewRepresentation

/-! Space-time mild identities restarted at arbitrary finite stopping times.
No pointwise density at a random endpoint is used here. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {τ : Ω → ℝ≥0} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {ξ : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {γ : ℝ} {a : Stable.Index}
    {W : WhiteNoise P F} {D : Stable.MarkedPRM a P F}

theorem WhiteEvolution.conv_clock (h : WhiteEvolution W γ ξ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock 2 0 T (integrand T γ u) ω ≠ ∞ := by
  filter_upwards [h.global_clock] with ω hw
  exact integrand_clock h.paths.predictable (by norm_num) (hw T).ne

theorem JumpEvolution.conv_clock (h : JumpEvolution D γ ξ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock a.val 0 T (integrand T γ u) ω ≠ ∞ := by
  filter_upwards [h.global_clock] with ω hw
  exact integrand_clock h.paths.predictable (zero_lt_one.trans a.property.1) (hw T).ne

theorem WhiteEvolution.mild (h : WhiteEvolution W γ ξ X u) (T : ℝ≥0) :
    ∃ M, Tail.Walsh W basis (integrand_pred h.paths.predictable T γ) (h.conv_clock T) M ∧
      ∀ᵐ ω ∂P, Represents T (ξ ω) u M ω := by
  obtain ⟨M,j⟩ := Tail.walsh_exists basis W (integrand_pred h.paths.predictable T γ) (h.conv_clock T)
  refine ⟨M,j,random_represents h.paths fun G => ?_⟩
  have hj := j.scalarize (test G)
  rw [integrand_pair] at hj
  obtain ⟨hp,hl,he⟩ := hj
  obtain ⟨_,_,hd⟩ := h.duality T G
  filter_upwards [he,hd] with ω hw hw'
  rw [inner_add_right,init_pair,hw T]
  exact hw'.2

theorem JumpEvolution.mild (h : JumpEvolution D γ ξ X u) (T : ℝ≥0) :
    ∃ M, Tail.Jump basis D (integrand T γ u) 0 T univ M ∧
      ∀ᵐ ω ∂P, Represents T (ξ ω) u M ω := by
  obtain ⟨M,j⟩ := Tail.jump_exists basis D (integrand_pred h.paths.predictable T γ)
    MeasurableSet.univ (h.conv_clock T)
  refine ⟨M,j,random_represents h.paths fun G => ?_⟩
  obtain ⟨I,hi,he⟩ := h.duality T G
  have hj := j.scalarize (integrand_pred h.paths.predictable T γ) MeasurableSet.univ
    (h.conv_clock T) (test G)
  rw [jump_field] at hj
  filter_upwards [he,hi.unique hj] with ω hw hω
  rw [hw.2,hω T,inner_add_right,init_pair]
  rfl

variable (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

theorem white_mild_at_stop (h : Gaussian.Solution W γ μ X u) (T : ℝ≥0) :
    ∃ M, Tail.Walsh (randomWhite W hτ) basis (integrand_pred
      (field hτ h.paths.predictable) T γ) (((white_of_solution h).restart hτ).conv_clock T) M ∧
      ∀ᵐ ω ∂P, Represents T (X (τ ω) ω) (density τ u) M ω :=
  ((white_of_solution h).restart hτ).mild T

theorem jump_mild_at_stop (h : Stable.LocalSolution D γ μ X u) (T : ℝ≥0) :
    ∃ M, Tail.Jump basis (randomPRM D hτ) (integrand T γ (density τ u)) 0 T univ M ∧
      ∀ᵐ ω ∂P, Represents T (X (τ ω) ω) (density τ u) M ω :=
  ((jump_of_solution h).restart hτ).mild T

end Unified.Shift
