import Unified.Laplace30.LanePair
import MarkedPass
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

variable {ι : Type*} [Countable ι]

theorem common_lanes {A : ι → Plane Ω → ℝ} {C : ι → ℕ → Plane Ω → ℝ}
    (hi : ∀ i, MemLp (A i) 2 (planeNoise P))
    (hj : ∀ i n, MemLp (C i n) 2 (planeNoise P))
    (he : ∀ i, Tendsto (fun n => ∫ z, (C i n z - A i z)^2 ∂planeNoise P)
      atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ t : ℝ ∂volume, ∀ᵐ ω ∂P,
      ∀ i, ∀ g : ℝ →ᵇ ℝ, HasCompactSupport g →
        Tendsto (fun n => ∫ x, C i (r n) (t,ω,x) * g x) atTop
          (𝓝 (∫ x, A i (t,ω,x) * g x)) := by
  let X (n : ℕ) (p : ℝ × Ω) (i : ι) := sqLane (C i n - A i) p
  obtain ⟨r,hr,hl⟩ := countable_subseq (P:=volume.prod P) (X:=X) (Y:=fun _ _ => 0)
    (fun i => lane_converges (f:=fun n => C i n - A i)
      (fun n => (hj i n).sub (hi i)) (he i))
  have ha : ∀ᵐ p ∂volume.prod P, ∀ i, MemLp (lane (A i) p) 2 :=
    ae_all_iff.mpr fun i => lane_mem (hi i)
  have hc : ∀ᵐ p ∂volume.prod P, ∀ i n, MemLp (lane (C i n) p) 2 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => lane_mem (hj i n)
  refine ⟨r,hr,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hl,Measure.ae_ae_of_ae_prod ha,
    Measure.ae_ae_of_ae_prod hc] with t ht hA hC
  filter_upwards [ht,hA,hC] with ω hw hwA hwC
  intro i g hg
  exact lane_pair_limit hg (fun n => hwC i (r n)) (hwA i) (hw i)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem clear_some (D : Stable.MarkedPRM a P F) (S : Strip) :
    ∀ᵐ ω ∂P, ∃ k, ω ∈ clearMarks D S k := by
  rw [ae_iff]
  apply le_bot_iff.mp
  exact ge_of_tendsto (clear_tail D S) (Eventually.of_forall fun k =>
    measure_mono fun ω hω hw => hω ⟨k,hw⟩)

end Unified.Laplace30.MarkedGrid
