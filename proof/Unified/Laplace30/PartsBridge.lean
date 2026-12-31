import Unified.Laplace30.RowParts
import Unified.Laplace30.EvolutionParts
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {g : ℝ →ᵇ ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {b : Strong.Fixed a.val} {μ : State} {Z : Paths.Process Ω} {v : Paths.Field Ω}
local instance : BorelSpace State := Theory15.stateBorel

variable {S : Strip} {H : ℝ≥0} {k n : ℕ}

theorem rows_of_parts (ok : RootAux.Admissible a.val γ)
    (e : SiteFacts P b γ H Y) (f : FrozenForward P b γ H Y)
    (c : ∀ S : Strip, Covers S b H → CellsTask D S b γ H Y)
    (l : ∀ S : Strip, Covers S b H → LineTask D S b γ H) :
    RowDynamics.{u} γ T H b := by
  obtain ⟨S,hS⟩ := covers_exists b H
  obtain ⟨V,u⟩ := DualOrder.physical_exists (.marked D) b ok
  exact .marked (D:=D) (V:=V) (evolution e f) (matched_of_parts u (l S hS) (c S hS))

theorem grid_loss_of_parts {L M δ : ℝ} (ok : RootAux.Admissible a.val γ)
    (ht : 0 < T) (hH : T < H) (hd : 0 ≤ δ)
    (e : SiteFacts P b γ H Y) (f : FrozenForward P b γ H Y)
    (c : ∀ S : Strip, Covers S b H → CellsTask D S b γ H Y)
    (l : ∀ S : Strip, Covers S b H → LineTask D S b γ H)
    (dual : DualOrder.DualSystems b ok H)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K) :
    GridLoss K L M δ :=
  (rows_of_parts ok e f c l).loss ok ht hH hd dual hs

theorem small_product_of_parts {L M : ℝ} (ok : RootAux.Admissible a.val γ)
    (ht : 0 < T) (hH : T < H)
    (e : SiteFacts P b γ H Y) (f : FrozenForward P b γ H Y)
    (c : ∀ S : Strip, Covers S b H → CellsTask D S b γ H Y)
    (l : ∀ S : Strip, Covers S b H → LineTask D S b γ H)
    (dual : DualOrder.DualSystems b ok H)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K) :
    SmallProduct K L M := by
  obtain ⟨S,hS⟩ := covers_exists b H
  obtain ⟨V,u⟩ := DualOrder.physical_exists (.marked D) b ok
  have atom := sampled_atomic ok hH (evolution e f) dual
    (matched_of_parts u (l S hS) (c S hS)) hs L M
  exact atom.small hs ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩ ht

end Unified.Laplace30.MarkedGrid
