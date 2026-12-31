import Unified.Laplace30.ActualSeparated
import Unified.Laplace30.MarkedWeak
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

theorem ForwardData.separated {δ L M : ℝ} (h : ForwardData.{u} γ T B)
    (ok : RootAux.Admissible α γ) (ht : 0 < T) (hd : 0 ≤ δ)
    (dual : DualOrder.DualSystems B ok T)
    (hs : SchemeTerminal.{u} (ofFixed B) γ T K) :
    ∃ R, Mesh.WeakPass K R ∧ Mesh.SeparatedProduct R L M δ := by
  cases h with
  | @white Λ n Q ip G iG jG b W dyn =>
    obtain ⟨Z,hZ⟩ := DualOrder.white_grids_exist W b γ ok T
    obtain ⟨V,u⟩ := DualOrder.physical_exists (.white W) b ok
    have law := WhiteGrid.grid_positive ht ok hZ
    have hc := (hZ.evolution ok ht dyn).compare ok ht dual
    exact ⟨Mesh.realized Q Z T, WhiteGrid.scheme_weak hs ok ht hZ,
      Mesh.separated_realized ok ht (WhiteGrid.actual_pass ht ok hZ u)
        (fun k x hx => (law k x hx).obs T ⟨T.coe_nonneg,le_rfl⟩) hc hd⟩
  | @marked Λ n Q ip G iG jG a b D V Z u e r =>
    have p := marked_pass ht r (fun k => (e k).law)
    exact ⟨Mesh.realized Q Z T, marked_weak hs ok ht u r (fun k => (e k).law),
      Mesh.separated_realized ok ht p
        (fun k x hx => ((e k).law x hx).obs T ⟨T.coe_nonneg,le_rfl⟩)
        (e.compare ok ht dual) hd⟩

/-- All unproved physical inputs sit on finite grids or cutoff reads.
For each time it suffices to work at sufficiently small xi on large intervals. -/
def DynamicInput (ok : RootAux.Admissible α γ) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∃ ξ₀ A : ℝ, 0 < ξ₀ ∧ 0 < A ∧
    ∀ b : Strong.Fixed α, b.ξ ≤ ξ₀ → Icc (-A) A ⊆ b.A →
      ForwardData.{u} γ T b ∧ DualOrder.DualSystems b ok T

theorem DynamicInput.separated (ok : RootAux.Admissible α γ)
    (h : DynamicInput.{u} ok) : Mesh.SeparatedPass.{u} α γ := by
  intro S ht L δ hd
  obtain ⟨ξ,A,hξ,hA,H⟩ := h S ht
  refine ⟨ξ,A,hξ,hA,?_⟩
  intro r hx ha P hs
  obtain ⟨h₁,h₂⟩ := H r.asFixed hx ha
  exact h₁.separated ok ht hd.le h₂ hs

theorem DynamicInput.vanishing (ok : RootAux.Admissible α γ)
    (h : DynamicInput.{u} ok) : VanishingGrid.{u} α γ :=
  (DynamicInput.separated ok h).grid

theorem short_dynamic_kernel {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (h : DynamicInput.{u} (α:=α) (γ:=γ) ⟨ha.1,ha.2,hg.1,hg.2⟩) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) :=
  short_grid_kernel ha hg (DynamicInput.vanishing _ h)

end Unified.Laplace30
