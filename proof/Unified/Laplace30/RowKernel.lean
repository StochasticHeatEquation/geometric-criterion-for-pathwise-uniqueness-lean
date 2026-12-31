import Unified.Laplace30.SampledProduct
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

/-- A replacement for ForwardData that uses no terminal read equations.
H is any later horizon and is chosen by the supplier of the coupling. -/
inductive RowDynamics (γ : ℝ) (T H : ℝ≥0) : {α : ℝ} → Strong.Fixed α → Prop where
  | white {Λ : Type u} [n : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 n} [G.IsComplete Q] [G.IsRightContinuous]
      {b : Strong.Fixed 2} (W : WhiteNoise Q G)
      (dyn : ∀ k : ℕ, DualOrder.WhiteDynkin W (k+2) b.ξ γ T) :
      RowDynamics γ T H b
  | marked {Λ : Type u} [n : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 n} [G.IsComplete Q] [G.IsRightContinuous]
      {a : Stable.Index} {b : Strong.Fixed a.val} {D : Stable.MarkedPRM a Q G}
      {V : State → Paths.Process Λ} {Z : DualOrder.GridFamily Λ}
      (e : DualOrder.GridEvolution Q b γ H Z)
      (h : ∀ μ, MarkedGrid.Matched D b γ H Z V μ) :
      RowDynamics γ T H b

theorem RowDynamics.loss {δ L M : ℝ} {H : ℝ≥0} (h : RowDynamics.{u} γ T H B)
    (ok : RootAux.Admissible α γ) (ht : 0 < T) (ht' : T < H) (hd : 0 ≤ δ)
    (dual : DualOrder.DualSystems B ok H)
    (hs : SchemeTerminal.{u} (ofFixed B) γ T K) :
    GridLoss K L M δ := by
  cases h with
  | @white Λ n Q ip G iG jG b W dyn =>
    obtain ⟨R,hR,hp⟩ := (ForwardData.white (b:=b) W dyn).separated
      (L:=L) (M:=M) ok ht hd (MarkedGrid.dual_mono dual ht'.le) hs
    exact hR.grid_loss hs.prob hp
  | @marked Λ n Q ip G iG jG a b D V Z e r =>
    exact (MarkedGrid.sampled_atomic ok ht' e dual r hs L M).grid hd

def RowInput (ok : RootAux.Admissible α γ) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∃ ξ₀ A : ℝ, 0 < ξ₀ ∧ 0 < A ∧
    ∀ b : Strong.Fixed α, b.ξ ≤ ξ₀ → Icc (-A) A ⊆ b.A →
      ∃ H : ℝ≥0, T < H ∧ RowDynamics.{u} γ T H b ∧ DualOrder.DualSystems b ok H

theorem RowInput.vanishing (ok : RootAux.Admissible α γ)
    (h : RowInput.{u} ok) : VanishingGrid.{u} α γ := by
  intro S ht L δ hd
  obtain ⟨ξ,A,hξ,hA,X⟩ := h S ht
  refine ⟨ξ,A,hξ,hA,?_⟩
  intro r hx ha P hs
  obtain ⟨H,hH,dyn,dual⟩ := X r.asFixed hx ha
  exact dyn.loss ok ht hH hd.le dual hs

theorem short_rows_kernel {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (h : RowInput.{u} (α:=α) (γ:=γ) ⟨ha.1,ha.2,hg.1,hg.2⟩) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) :=
  short_grid_kernel ha hg (RowInput.vanishing _ h)

end Unified.Laplace30
