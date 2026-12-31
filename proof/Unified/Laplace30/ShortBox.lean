import Unified.Laplace30.QuietKernel
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}

/-- All bounded nonnegative Borel tests with a common bound on their support.
The order of the regularization choices is independent of the test and starts. -/
def boxTests (L B : ℝ) :=
  {f : ℝ → ℝ | Test f L ∧ ∀ x : ℝ, B < |x| → f x = 0}

theorem box_decay (L B : ℝ) : UniformDecay (boxTests L B) := by
  intro ε he
  refine ⟨B+1,fun f hf x hx => ?_⟩
  rw [hf.2 x (by linarith)]
  exact he.le

theorem short_box_kernel {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (grid : VanishingGrid.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ L B ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f : ℝ → ℝ, Test f L → (∀ x : ℝ, B < |x| → f x = 0) →
      ∀ μ ν : State, 0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
        (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) := by
  obtain ⟨C,hC,h⟩ := short_grid_kernel ha hg grid
  refine ⟨C,hC,?_⟩
  intro T ht L B ε he
  obtain ⟨ξ₀,R,hξ,hR,hp⟩ := h T ht (boxTests L B) L (fun f hf => hf.1) (box_decay L B) ε he
  exact ⟨ξ₀,R,hξ,hR,fun r u v P hs f hf hB => hp r u v P hs f ⟨hf,hB⟩⟩

theorem short_box_cut {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (grid : VanishingGrid.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ L B ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ f : ℝ → ℝ, Test f L → (∀ x : ℝ, B < |x| → f x = 0) →
      ∀ μ ν : State, ∀ (X Y : Paths.Process Ω) (a b : Paths.Field Ω),
      SchemePath D r.scheme γ (μ+ν) X a → SchemePath D r.scheme γ μ Y b →
      let A := ∫ ω, payoff f (Y T ω) ∂Q
      let E := ∫ ω, payoff f (X T ω) ∂Q
      0 ≤ A-E ∧ A-E ≤ A * (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) := by
  obtain ⟨C,hC,h⟩ := short_grid_cut ha hg grid
  refine ⟨C,hC,?_⟩
  intro T ht L B ε he
  obtain ⟨ξ₀,R,hξ,hR,hp⟩ := h T ht (boxTests L B) L (fun f hf => hf.1) (box_decay L B) ε he
  refine ⟨ξ₀,R,hξ,hR,?_⟩
  intro r u v Ω m Q ip F iF jF D f hf hB
  exact hp r u v Ω Q F D f ⟨hf,hB⟩

end Unified.Laplace30
