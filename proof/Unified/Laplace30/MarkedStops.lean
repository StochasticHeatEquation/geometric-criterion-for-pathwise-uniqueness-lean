import Unified.Laplace30.PartsBridge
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

open Couple Conv in
theorem marked_energy (h : ClockRoot.MarkedEquation D b.scheme γ μ N v) :
    LocallySquareIntegrable P (realField v) := by
  intro s
  obtain ⟨M,_,hm⟩ := Conv.RootPath.marked_mild h s
  filter_upwards [hm] with ω hw
  have he : MemLp (Lip.slice (realField v) ω) 2 (Clock.spaceTime s) := by
    rw [spaceTime_eq]
    refine (hw.2.1.restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    simp only [Conv.field,Set.indicator_of_mem hp]
    rfl
  have hf := he.eLpNorm_lt_top
  rw [Lip.norm_energy (real_pred h.choose.predictable)] at hf
  intro hh
  rw [hh, ENNReal.top_rpow_of_pos (by norm_num)] at hf
  exact lt_irrefl _ hf


theorem energy_full (h : SchemePath (.marked D) b.scheme γ μ Z v) (H : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ n, (H : WithTop ℝ≥0) < energyStop (realField v) n ω := by
  have e : ClockRoot.MarkedEquation D b.scheme γ μ Z v := ⟨h.data,h.equation⟩
  have hf := marked_energy e
  filter_upwards [(hf.isLocalizingSequence (real_pred e.choose.predictable)).tendsto_top]
    with ω hw
  exact (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top H))).exists

theorem frame_substop {τ : Ω → WithTop ℝ≥0}
    (h : SchemePath (.marked D) b.scheme γ μ Z v)
    (hτ : IsStoppingTime F τ) (hsub : τ ≤ energyStop (realField v) n) :
    Measurable (frame H (stopField τ (realField v))) ∧
    MemLp (frame H (stopField τ (realField v))) 2 (planeNoise P) := by
  have hp := real_pred h.data.predictable
  have hm := (window_pred (H:ℝ) (hp.stopField hτ)).measurable_zeroExtend
  refine ⟨hm,(frame_stop_L2 (H:ℝ) hp n).mono hm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)⟩
  rw [frame_value,frame_value]
  by_cases ht : z.1 ∈ Ioo 0 (H:ℝ)
  · rw [ite_eq_left ht,ite_eq_left ht]
    unfold stopField
    by_cases he : (z.1.toNNReal : WithTop ℝ≥0) ≤ τ z.2.1
    · have hp' : 0 < z.1.toNNReal := Real.toNNReal_pos.mpr ht.1
      rw [ite_eq_left (And.intro hp' he),ite_eq_left (And.intro hp' (he.trans (hsub z.2.1)))]
    · rw [ite_eq_right (fun h => he h.2),norm_zero]
      exact norm_nonneg _
  · simp [ht]

end Unified.Laplace30.MarkedGrid
