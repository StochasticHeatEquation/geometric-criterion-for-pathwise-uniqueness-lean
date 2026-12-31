import Unified.Laplace30.CommonStrip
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

/-- Fixed upper cutoff and a single actual line, without terminal reads. -/
structure FreeWitness (D : Stable.MarkedPRM a P F) (S : Strip) (b : Strong.Fixed a.val)
    (γ : ℝ) (H : ℝ≥0) (μ : State) (v : Paths.Field Ω) (k : ℕ) where
  z : Plane Ω → ℝ
  window : confined H z
  meas : Measurable z
  sq : MemLp z 2 (planeNoise P)
  eqn : FreeRow D S (show 0 < (k:ℝ)+1 by positivity) μ.toMeasure H z
    (emit b.A b.ξ γ loc z)
  same : ∀ᵐ p ∂planeNoise P, p.1 ∈ Ioo 0 (H:ℝ) → p.2.1 ∈ clearMarks D S k →
    z p = realField v p.1.toNNReal p.2.1 p.2.2

/-- One grid at one upper cutoff. The grid label n uses n+2 cells per unit. -/
structure CellWitness (D : Stable.MarkedPRM a P F) (S : Strip) (b : Strong.Fixed a.val)
    (γ : ℝ) (H : ℝ≥0) (Y : DualOrder.GridFamily Ω) (μ : State) (k n : ℕ) where
  z : Plane Ω → ℝ
  window : confined H z
  meas : Measurable z
  sq : MemLp z 2 (planeNoise P)
  eqn : GridRow D S (show 0 < (k:ℝ)+1 by positivity) μ.toMeasure (n+2) H z
    (emit b.A b.ξ γ (Theory12.midpoint (n+2) ∘ loc) z)
  same : ∀ᵐ p ∂planeNoise P, p.1 ∈ Ioo 0 (H:ℝ) → p.2.1 ∈ clearMarks D S k →
    z p = stairAt Y μ n p.1 p.2.1 p.2.2

def assemble (l : FreeWitness D S b γ H μ v k)
    (c : ∀ n, CellWitness D S b γ H Y μ k n) : CutRows D S b γ H Y μ v k where
  free := l.z
  grid n := (c n).z
  free_window := l.window
  grid_window n := (c n).window
  free_meas := l.meas
  grid_meas n := (c n).meas
  free_l2 := l.sq
  grid_l2 n := (c n).sq
  free_eq := l.eqn
  grid_eq n := (c n).eqn
  agree := by
    filter_upwards [l.same,ae_all_iff.mpr (fun n => (c n).same)] with p hp hc
    exact fun ht hq => ⟨hp ht hq,fun n => hc n ht hq⟩

def LineTask (D : Stable.MarkedPRM a P F) (S : Strip) (b : Strong.Fixed a.val)
    (γ : ℝ) (H : ℝ≥0) : Prop :=
  ∀ (μ : State) (Z : Paths.Process Ω) (v : Paths.Field Ω),
    SchemePath (.marked D) b.scheme γ μ Z v →
    ∀ k, Nonempty (FreeWitness D S b γ H μ v k)

def CellsTask (D : Stable.MarkedPRM a P F) (S : Strip) (b : Strong.Fixed a.val)
    (γ : ℝ) (H : ℝ≥0) (Y : DualOrder.GridFamily Ω) : Prop :=
  ∀ (μ : State) (k n : ℕ), Nonempty (CellWitness D S b γ H Y μ k n)

theorem matched_of_parts (u : DualOrder.Physical (.marked D) b γ U)
    (l : LineTask D S b γ H) (c : CellsTask D S b γ H Y) (μ : State) :
    Matched D b γ H Y U μ := by
  obtain ⟨v,hv⟩ := u μ
  exact ⟨v,hv,S,fun k => ⟨assemble (Classical.choice (l μ (U μ) v hv k))
    (fun n => Classical.choice (c μ k n))⟩⟩

end Unified.Laplace30.MarkedGrid
