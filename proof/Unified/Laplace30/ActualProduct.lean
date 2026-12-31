import ActualSites14
import Unified.Laplace30.OrderOne
import Unified.Laplace30.OrderR8
import Unified.Laplace30.CommonGrid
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

variable {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {b : Strong.Fixed δ.val} {a : RootAux.Admissible δ.val γ}

theorem one_product (ok : RootAux.Admissible α γ)
    (ht : 0 < T) (x : DualOrder.OneRealization.{u} ok T B) :
    ProductAt.{u} γ T B := by
  have x' := x
  obtain ⟨Λ,m,Q,iq,G,iG,jG,D,V,p,_⟩ := x'
  let _ := m
  let _ := iq
  let _ := iG
  let _ := jG
  refine ⟨Λ,m,Q,iq,G,iG,jG,D,V,p,?_⟩
  intro f cf _ L hf
  have e : ∀ μ : State, ∃ (X : Paths.Process Λ) (v : Paths.Field Λ),
      SchemePath D B.scheme γ μ X v ∧ Q.map (X T) = DualOrder.laws Q V T μ := by
    intro μ
    obtain ⟨v,hv⟩ := p μ
    exact ⟨V μ,v,hv,rfl⟩
  exact DualOrder.product_one (d:=D) (b:=B) (a:=ok) _ e ht x cf hf.nonneg hf.bound

theorem from_one (ok : RootAux.Admissible α γ)
    (h : DualOrder.PhysicalInput.{u} ok) : ProductSupply.{u} α γ := by
  intro T ht
  obtain ⟨ξ,R,hξ,hR,H⟩ := h T ht
  exact ⟨ξ,R,hξ,hR,fun B hB => one_product ok ht (H B hB.1 hB.2)⟩

theorem grid_from_one (ok : RootAux.Admissible α γ)
    (h : DualOrder.PhysicalInput.{u} ok) : VanishingGrid.{u} α γ :=
  (from_one ok h).grid ok

theorem grid_from_dynamic (ok : RootAux.Admissible α γ)
    (h : DualOrder.PhysicalInput.{u} ok) : VanishingGrid.{u} α γ :=
  (DualOrder.dynamic_r8 ok h).vanishing ok

/-- The actual finite-dimensional marked motion supplies the whole
forward part for any physical reference field. Only reads remain. -/
theorem marked_one (p : DualOrder.Physical (.marked N) b γ U)
    (r : DualOrder.MarkedRows N b a U T) :
    DualOrder.OneRealization.{u} a T b := by
  refine ⟨Ω,m,P,inferInstance,F,inferInstance,inferInstance,.marked N,U,p,?_⟩
  change DualOrder.MarkedRows N b a U T ∧ DualOrder.MarkedLocal N b a T
  exact ⟨r,DualOrder.marked_local_actual N b a T⟩

theorem marked_product {L M : ℝ} (ht : 0 < T)
    (p : DualOrder.Physical (.marked N) b γ U)
    (r : DualOrder.MarkedRows N b a U T)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K) : SmallProduct K L M :=
  small_of_product a (one_product a ht (marked_one p r)) hs

theorem marked_product_full (ht : 0 < T)
    (p : DualOrder.Physical (.marked N) b γ U)
    (r : DualOrder.MarkedRows N b a U T)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (μ ν : State) :
    value K f μ * value K f ν ≤ value K f (μ+ν) := by
  have h : SmallProduct K L (mass ν+1) := marked_product ht p r hs
  exact h.extend_test hs a ht hf μ ν (lt_add_one _)

end Unified.Laplace30.ShortTransfer
