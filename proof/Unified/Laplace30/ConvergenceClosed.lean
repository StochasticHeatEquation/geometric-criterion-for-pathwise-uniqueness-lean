import DM34MeshTask
import Unified.Laplace30.Line34Task
import Unified.Laplace30.ActualShort

/-! The marked line and mesh readouts are taken on exactly the same
driver and physical realization. They work for every fixed coefficient. -/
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
    {b : Strong.Fixed δ.val}

theorem physical_marked_rows (p : DualOrder.Physical (.marked N) b γ U)
    (ok : RootAux.Admissible δ.val γ) (ht : 0 < T) :
    DualOrder.MarkedRows N b ok U T :=
  DualOrder.rows_of_tasks (p.lineTask ok ht) (DualOrder.mesh_task N b ok T)

theorem stable_sides_actual (α γ : ℝ) : StableSides.{u} α γ := by
  intro δ _ Λ n Q ip G iG jG D B ok T ht
  obtain ⟨V,p⟩ := DualOrder.physical_exists (.marked D) B ok
  exact ⟨V,p,p.lineTask ok ht,DualOrder.mesh_task D B ok T⟩

theorem stable_near_actual (α γ : ℝ) : StableNear.{u} α γ :=
  (stable_sides_actual α γ).near

theorem vanishing_actual (ok : RootAux.Admissible α γ) : VanishingGrid.{u} α γ :=
  near_grid ok (stable_near_actual α γ)

/-- The product is true for the entire bounded Borel class and all finite
starts, at every fixed positive regularization and positive time. -/
theorem product_actual (ok : RootAux.Admissible α γ)
    (r : Regularization α) (ht : 0 < T) (hs : SchemeTerminal.{u} r γ T K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (μ ν : State) :
    value K f μ * value K f ν ≤ value K f (μ+ν) :=
  sides_product ok (stable_sides_actual α γ) r ht hs hf μ ν

theorem small_product_actual (ok : RootAux.Admissible α γ)
    (r : Regularization α) (ht : 0 < T) (hs : SchemeTerminal.{u} r γ T K)
    (L M : ℝ) : SmallProduct K L M :=
  fun _f hf _ _ _ _ μ ν _ _ _ _ => product_actual ok r ht hs hf μ ν

end Unified.Laplace30.ShortTransfer
