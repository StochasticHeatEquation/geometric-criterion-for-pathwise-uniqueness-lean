import Unified.Laplace30.AfterTimes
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

/- At a generic time, the original weak data give precisely the
left-limit measure required for passage from the right. -/
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem prior_observe (h : Paths.WeakData P F α μ Z v) (g : ℝ →ᵇ ℝ) :
    ∀ᵐ t : ℝ ∂volume, 0 < t → ∀ᵐ ω ∂P,
      observe g (prior Z t ω) = ∫ x, realField v t.toNNReal ω x * g x := by
  have ha := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.leftDensity)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp ha] with s hs
  intro hs'
  filter_upwards [hs hs'] with ω hw
  have hd : (prior Z s ω : Measure ℝ) = Paths.densityMeasure (v s.toNNReal ω) := hw
  have hm : Measurable (v s.toNNReal ω) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := h.predictable
    exact hv.comp ((measurable_const (a := (s.toNNReal,ω))).prodMk measurable_id)
  unfold observe
  rw [hd,Paths.densityMeasure,integral_withDensity_eq_integral_smul hm]
  simp only [realField, NNReal.smul_def,smul_eq_mul]

def stairAt (Y : DualOrder.GridFamily Ω) (μ : State) (n : ℕ) (t : ℝ) (ω : Ω) :=
  stair (DualOrder.vector n (Y n (DualOrder.start n μ) t ω))

def readAt (Y : DualOrder.GridFamily Ω) (μ : State) (n : ℕ) (t : ℝ) (ω : Ω) :=
  DualOrder.reading n (Y n (DualOrder.start n μ) t ω)

omit m in
theorem stair_observe (g : ℝ →ᵇ ℝ) (n : ℕ) (t : ℝ) (ω : Ω)
    (hp : Y n (DualOrder.start n μ) t ω ∈ DualOrder.Lattice.cone (DualOrder.domain n)) :
    observe g (readAt Y μ n t ω) = ∫ x, stairAt Y μ n t ω x * g x := by
  unfold readAt DualOrder.reading stairAt
  rw [observe_cell _ (DualOrder.vector n (Y n (DualOrder.start n μ) t ω)) (fun i => hp i.val i.property),cell_integral (Nat.succ_pos (n+1))]

end Unified.Laplace30.MarkedGrid
