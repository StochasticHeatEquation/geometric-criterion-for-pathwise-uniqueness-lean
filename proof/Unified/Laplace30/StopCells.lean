import Unified.Laplace30.CellStop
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

variable {τ : Ω → WithTop ℝ≥0}

def stoppedCells (c : ∀ n, CellWitness D S b γ H Y μ k n)
    (τ : Ω → WithTop ℝ≥0) (n : ℕ) :=
  clip τ (c n).z

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem stoppedCells_slices (c : ∀ n, CellWitness D S b γ H Y μ k n)
    (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ t : ℝ ∂volume, t ∈ Ioo 0 (H:ℝ) → ∀ᵐ ω ∂P, ω ∈ clearMarks D S k →
      alive τ t ω → ∀ n, (fun x => stoppedCells c τ n (t,ω,x)) =ᵐ[volume]
        stairAt Y μ n t ω := by
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_all_iff.mpr fun n => (c n).same)] with t ht
  intro h
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with ω hw
  intro hq ha n
  filter_upwards [hw] with x hx
  unfold stoppedCells clip
  dsimp only
  split_ifs with he
  · exact hx n h hq
  · exact (he ⟨Real.toNNReal_pos.mpr h.1,ha⟩).elim

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem stoppedCells_finite (c : ∀ n, CellWitness D S b γ H Y μ k n)
    (hτ : IsStoppingTime F τ) (n : ℕ) :
    confined H (stoppedCells c τ n) ∧ Measurable (stoppedCells c τ n) ∧
      MemLp (stoppedCells c τ n) 2 (planeNoise P) :=
  ⟨fun z hz => clip_zero ((c n).window z hz) τ,
    plane_clip_meas hτ (c n).meas,plane_clip_mem hτ (c n).meas (c n).sq⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem stoppedCells_eq (c : ∀ n, CellWitness D S b γ H Y μ k n)
    (hτ : IsStoppingTime F τ) (n : ℕ) :
    UntilGrid D S (show 0 < (k:ℝ)+1 by positivity) μ.toMeasure (n+2) H
      (alive τ) (stoppedCells c τ n)
      (emit b.A b.ξ γ (Theory12.midpoint (n+2) ∘ loc) (stoppedCells c τ n)) :=
  grid_stop hτ (c n).window (c n).eqn

end Unified.Laplace30.MarkedGrid
