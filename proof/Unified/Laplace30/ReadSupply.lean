import L38WhiteLocal
import Unified.Laplace30.ActualProduct
import Unified.Laplace30.ActualRows
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open Unified.Local16.Window05 (massPower)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.ShortTransfer
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}

/-- The finite marked formula and the dual law are already theorems.
The white case has no remaining read or forward assumption. -/
def ReadRequirement (T : ℝ≥0) (U : State → Paths.Process Ω) :
    {α : ℝ} → ClockRoot.Driver P F α → Strong.Fixed α → RootAux.Admissible α γ → Prop
  | _,.white _,_,_ => True
  | _,.marked N,b,a => DualOrder.MarkedRows N b a U T

theorem pass_one (ok : RootAux.Admissible α γ)
    (p : DualOrder.Physical d B γ U) (r : ReadRequirement T U d B ok) :
    DualOrder.OneRealization.{u} ok T B := by
  cases d with
  | white W => exact ⟨Ω,m,P,inferInstance,F,inferInstance,inferInstance,.white W,U,p,DualOrder.white_local W B ok T⟩
  | @marked δ N => exact marked_one p r

def ActualSupply (ok : RootAux.Admissible α γ) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧
    ∀ B : Strong.Fixed α, atThreshold B ξ R →
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (D : ClockRoot.Driver P F α) (U : State → Paths.Process Ω),
      DualOrder.Physical D B γ U ∧ ReadRequirement T U D B ok

theorem ActualSupply.physical (ok : RootAux.Admissible α γ) (h : ActualSupply.{u} ok) :
    DualOrder.PhysicalInput.{u} ok := by
  intro T ht
  obtain ⟨ξ,R,hξ,hR,H⟩ := h T ht
  refine ⟨ξ,R,hξ,hR,?_⟩
  intro B hx hr
  obtain ⟨Λ,n,Q,iq,G,iG,jG,D,V,p,r⟩ := H B ⟨hx,hr⟩
  let _ := n
  let _ := iq
  let _ := iG
  let _ := jG
  exact pass_one ok p r

theorem ActualSupply.grid (ok : RootAux.Admissible α γ) (h : ActualSupply.{u} ok) :
    VanishingGrid.{u} α γ := grid_from_one ok (h.physical ok)

theorem short_actual_supply {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (h : ActualSupply.{u} (α:=α) (γ:=γ) ⟨ha.1,ha.2,hg.1,hg.2⟩) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) :=
  short_grid_kernel ha hg (h.grid _)

end Unified.Laplace30.ShortTransfer
