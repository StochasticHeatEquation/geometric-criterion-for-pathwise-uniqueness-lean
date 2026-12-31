import Unified.RenewFull
import Unified.RenewEnergy
import Unified.RenewCompact

/-! Consequences of the original equations, including the joint law with
the stopped state. One shifted driver works for both members of a coupling. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable Unified.Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {τ : Ω → ℝ≥0} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {ξ η : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {γ : ℝ} {a : Index}
    {W : WhiteNoise P F} {D : MarkedPRM a P F}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

def Energy (P : Measure Ω) (j : ℝ) (u : Paths.Field Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    (∫⁻ p, power u j ω p ∂spaceTime T) < ∞ ∧
    MemLp (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) 2 (spaceTime T)

def TypicalDelay (P : Measure Ω) (X : Paths.Process Ω) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∃ v : Ω → ℝ → ℝ≥0,
    (∀ x, Measurable fun ω => v ω x) ∧
    ∀ᵐ ω ∂P, Continuous (v ω) ∧ (X s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (v ω)

theorem restart_white (h : Gaussian.Solution W γ μ X u) :
    WhiteEvolution (randomWhite W hτ) γ (state τ X) (path τ X) (density τ u) ∧
    Measurable[hτ.measurableSpace] (state τ X) ∧
    P.map (fun ω => (state τ X ω,samples (randomWhite W hτ).value id ω)) =
      (P.map (state τ X)).prod (P.map (samples W.value id)) ∧
    Energy P (2*γ) (density τ u) ∧ TypicalDelay P (path τ X) := by
  have hz := read_stopping hτ h.paths.adapted h.paths.cadlag
  exact ⟨(white_of_solution h).restart hτ, hz, white_joint_past hτ W hz,
    gaussian_energy h τ,delay_density hτ h.paths⟩

theorem coupled_white (hx : WhiteEvolution W γ ξ X u) (hy : WhiteEvolution W γ η Y v) :
    WhiteEvolution (randomWhite W hτ) γ (state τ X) (path τ X) (density τ u) ∧
    WhiteEvolution (randomWhite W hτ) γ (state τ Y) (path τ Y) (density τ v) ∧
    P.map (fun ω => ((state τ X ω,state τ Y ω),samples (randomWhite W hτ).value id ω)) =
      (P.map (fun ω => (state τ X ω,state τ Y ω))).prod (P.map (samples W.value id)) :=
  ⟨hx.restart hτ,hy.restart hτ,white_joint_past hτ W
    ((read_stopping hτ hx.paths.adapted hx.paths.cadlag).prodMk
      (read_stopping hτ hy.paths.adapted hy.paths.cadlag))⟩

theorem restart_jump (h : Stable.LocalSolution D γ μ X u) :
    JumpEvolution (randomPRM D hτ) γ (state τ X) (path τ X) (density τ u) ∧
    Measurable[hτ.measurableSpace] (state τ X) ∧
    P.map (fun ω => (state τ X ω,profile (randomPRM D hτ).count id ω)) =
      (P.map (state τ X)).prod (P.map (profile D.count id)) ∧
    Energy P (a.val*γ) (density τ u) ∧ TypicalDelay P (path τ X) := by
  have hz := read_stopping hτ h.paths.adapted h.paths.cadlag
  exact ⟨(jump_of_solution h).restart hτ, hz, jump_joint_past hτ D hz,
    stable_energy h τ,delay_density hτ h.paths⟩

theorem coupled_jump (hx : JumpEvolution D γ ξ X u) (hy : JumpEvolution D γ η Y v) :
    JumpEvolution (randomPRM D hτ) γ (state τ X) (path τ X) (density τ u) ∧
    JumpEvolution (randomPRM D hτ) γ (state τ Y) (path τ Y) (density τ v) ∧
    P.map (fun ω => ((state τ X ω,state τ Y ω),profile (randomPRM D hτ).count id ω)) =
      (P.map (fun ω => (state τ X ω,state τ Y ω))).prod (P.map (profile D.count id)) :=
  ⟨hx.restart hτ,hy.restart hτ,jump_joint_past hτ D
    ((read_stopping hτ hx.paths.adapted hx.paths.cadlag).prodMk
      (read_stopping hτ hy.paths.adapted hy.paths.cadlag))⟩

end Unified.Shift
