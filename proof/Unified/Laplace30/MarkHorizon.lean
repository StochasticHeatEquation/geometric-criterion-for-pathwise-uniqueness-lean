import Unified.Laplace30.FirstMark
import Unified.Laplace30.MarkedStops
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

open Gaussian Shift.Endpoint

def markWindow (a : Stable.Index) (S : Strip) (k : ℕ) :=
  largeWindow a S.mT S.mB S.fT S.fB k

def horizon (D : Stable.MarkedPRM a P F) (S : Strip) (v : Paths.Field Ω) (i : ℕ × ℕ) :=
  firstMark D (markWindow a S i.1) ⊓ energyStop (realField v) i.2

def alive (τ : Ω → WithTop ℝ≥0) (s : ℝ) (ω : Ω) :=
  (s.toNNReal : WithTop ℝ≥0) ≤ τ ω

def stoppedLine (H : ℝ≥0) (v : Paths.Field Ω) (τ : Ω → WithTop ℝ≥0) :=
  frame H (stopField τ (realField v))

omit [F.IsComplete P] in
theorem horizon_stop (p : PredictableField F (realField v)) (D : Stable.MarkedPRM a P F)
    (S : Strip) (i : ℕ × ℕ) :
    IsStoppingTime F (horizon D S v i) :=
  (firstMark_stop D _).min (p.isStoppingTime_energyStop i.2)

theorem stoppedLine_finite (h : SchemePath (.marked D) b.scheme γ μ Z v)
    (H : ℝ≥0) (S : Strip) (i : ℕ × ℕ) :
    Measurable (stoppedLine H v (horizon D S v i)) ∧
    MemLp (stoppedLine H v (horizon D S v i)) 2 (planeNoise P) :=
  frame_substop (H:=H) (n:=i.2) h (horizon_stop (real_pred h.data.predictable) D S i)
    inf_le_right

theorem horizon_full (h : SchemePath (.marked D) b.scheme γ μ Z v)
    (H : ℝ≥0) (S : Strip) :
    ∀ᵐ ω ∂P, ∃ i : ℕ × ℕ, ω ∈ clearMarks D S i.1 ∧
      (H : WithTop ℝ≥0) ≤ horizon D S v i ω := by
  filter_upwards [clear_some D S,energy_full h H,
    ae_all_iff.mpr (fun k => firstMark_top D (markWindow a S k))] with ω hq hm hc
  obtain ⟨k,hk⟩ := hq
  obtain ⟨n,hn⟩ := hm
  refine ⟨(k,n),hk,le_inf ?_ hn.le⟩
  change (H : WithTop ℝ≥0) ≤ firstMark D (markWindow a S k) ω
  rw [hc k hk]
  exact le_top

omit m in
theorem stoppedLine_value {τ : Ω → WithTop ℝ≥0} {s : ℝ} {ω : Ω}
    (ht : s ∈ Ioo 0 (H:ℝ)) (x : ℝ) (h : alive τ s ω) :
    stoppedLine H v τ (s,ω,x) = realField v s.toNNReal ω x := by
  unfold stoppedLine
  rw [frame_value,ite_eq_left ht,stopField]
  split_ifs with he
  · rfl
  · exact (he ⟨Real.toNNReal_pos.mpr ht.1,h⟩).elim

omit m in
theorem stoppedLine_zero {τ : Ω → WithTop ℝ≥0} {s : ℝ} {ω : Ω}
    (ht : s ∈ Ioo 0 (H:ℝ)) (x : ℝ) (h : ¬ alive τ s ω) :
    stoppedLine H v τ (s,ω,x) = 0 := by
  unfold stoppedLine
  rw [frame_value,ite_eq_left ht,stopField,ite_eq_right (fun e => h e.2)]

end Unified.Laplace30.MarkedGrid
