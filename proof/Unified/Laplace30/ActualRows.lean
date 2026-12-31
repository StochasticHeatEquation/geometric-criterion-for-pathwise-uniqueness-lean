import ActualSites14
import Unified.Laplace30.OrderFiniteActual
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

open MarkedGrid
open Unified.Theory12.DC30 (Strip)
variable {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {b : Strong.Fixed δ.val} {a : RootAux.Admissible δ.val γ} {H : ℝ≥0}

theorem actual_sites (z : DualOrder.MarkedGrids N b a Y) (H : ℝ≥0) :
    SiteFacts P b γ H Y ∧ FrozenForward P b γ H Y := by
  have e := z.actual_evolution H
  exact ⟨⟨fun n => (e n).law, fun n => (e n).initial, fun n => (e n).moment⟩,
    fun n => (e n).dynkin⟩

theorem marked_stopped_product {L M : ℝ} (ht : 0 < T) (hH : T < H)
    (z : DualOrder.MarkedGrids N b a Y)
    (c : ∀ S : Strip, Covers S b H → CellsTask N S b γ H Y)
    (l : ∀ S : Strip, Covers S b H → QuietLineTask N S b γ H)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K) : SmallProduct K L M :=
  small_product_quiet a ht hH (actual_sites z H).1 (actual_sites z H).2 c l
    (DualOrder.all_dual b a H) hs

theorem marked_line_product {L M : ℝ} (ht : 0 < T) (hH : T < H)
    (z : DualOrder.MarkedGrids N b a Y)
    (c : ∀ S : Strip, Covers S b H → CellsTask N S b γ H Y)
    (l : ∀ S : Strip, Covers S b H → LineTask N S b γ H)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K) : SmallProduct K L M :=
  small_product_of_parts a ht hH (actual_sites z H).1 (actual_sites z H).2 c l
    (DualOrder.all_dual b a H) hs

/-- Canonical grid selection precedes every use of the cell witness.
No choice of dual cutoff or forward equation is left to the caller. -/
theorem actual_quiet_loss {L M ε : ℝ} (hH : T < H) (he : 0 ≤ ε)
    (c : ∀ Y : DualOrder.GridFamily Ω, DualOrder.MarkedGrids N b a Y →
      ∀ S : Strip, Covers S b H → CellsTask N S b γ H Y)
    (l : ∀ S : Strip, Covers S b H → QuietLineTask N S b γ H)
    (hs : SchemeTerminal.{u} (ofFixed b) γ T K) :
    GridLoss K L M ε := by
  obtain ⟨Y,z,e,_⟩ := DualOrder.marked_grids_actual N b a
  obtain ⟨S,hS⟩ := covers_exists b H
  obtain ⟨V,u⟩ := DualOrder.physical_exists (.marked N) b a
  exact (quiet_atomic a hH (e H) (DualOrder.all_dual b a H) u (c Y z S hS)
    (l S hS) hs L M).grid he

end Unified.Laplace30.ShortTransfer
