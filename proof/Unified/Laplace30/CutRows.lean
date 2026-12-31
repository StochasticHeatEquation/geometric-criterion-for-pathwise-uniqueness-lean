import Unified.Laplace30.CommonLanes
import Unified.Laplace30.PriorObserve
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

variable {S : Strip} {H : ℝ} {k : ℕ}

/-- Two cutoff field equations on the same PRM. Agreement on the quiet
event is only required in product measure, never at specified times. -/
structure CutRows (D : Stable.MarkedPRM a P F) (S : Strip) (b : Strong.Fixed a.val)
    (γ H : ℝ) (Y : DualOrder.GridFamily Ω) (μ : State) (v : Paths.Field Ω) (k : ℕ) where
  free : Plane Ω → ℝ
  grid : ℕ → Plane Ω → ℝ
  free_window : confined H free
  grid_window : ∀ n, confined H (grid n)
  free_meas : Measurable free
  grid_meas : ∀ n, Measurable (grid n)
  free_l2 : MemLp free 2 (planeNoise P)
  grid_l2 : ∀ n, MemLp (grid n) 2 (planeNoise P)
  free_eq : FreeRow D S (show 0 < (k:ℝ)+1 by positivity) μ.toMeasure H free
    (emit b.A b.ξ γ loc free)
  grid_eq : ∀ n, GridRow D S (show 0 < (k:ℝ)+1 by positivity) μ.toMeasure (n+2) H
    (grid n) (emit b.A b.ξ γ (midpoint (n+2) ∘ loc) (grid n))
  agree : ∀ᵐ z ∂planeNoise P, z.1 ∈ Ioo 0 H → z.2.1 ∈ clearMarks D S k →
    free z = realField v z.1.toNNReal z.2.1 z.2.2 ∧
      ∀ n, grid n z = stairAt Y μ n z.1 z.2.1 z.2.2

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem CutRows.energy (c : CutRows D S b γ H Y μ v k)
    (ok : RootAux.Admissible a.val γ) (ht : 0 < H) :
    Tendsto (fun n => ∫ z, (c.grid n z - c.free z)^2 ∂planeNoise P) atTop (𝓝 0) := by
  have hp : 0 < a.val := zero_lt_one.trans ok.lower
  exact marked_field_limit (μ:=μ.toMeasure) (Z:=c.grid) (Y:=c.free) (D:=D) (S:=S)
    (hK:=show 0 < (k:ℝ)+1 by positivity) ht b.pos
    ((by positivity : (0:ℝ) ≤ 1/a.val).trans ok.power) ok.sub.le
    (convex_iff_ordConnected.mpr b.interval) c.free_window c.grid_window c.free_meas
    c.grid_meas c.free_l2 c.grid_l2 c.grid_eq c.free_eq

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem CutRows.slices (c : CutRows D S b γ H Y μ v k) :
    ∀ᵐ t : ℝ ∂volume, t ∈ Ioo 0 H → ∀ᵐ ω ∂P, ω ∈ clearMarks D S k →
      (fun x => c.free (t,ω,x)) =ᵐ[volume] realField v t.toNNReal ω ∧
      ∀ n, (fun x => c.grid n (t,ω,x)) =ᵐ[volume] stairAt Y μ n t ω := by
  filter_upwards [Measure.ae_ae_of_ae_prod c.agree] with t ht
  intro h
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with ω hw
  intro hq
  exact ⟨hw.mono fun _ hx => (hx h hq).1,fun n => hw.mono fun _ hx => (hx h hq).2 n⟩

end Unified.Laplace30.MarkedGrid
