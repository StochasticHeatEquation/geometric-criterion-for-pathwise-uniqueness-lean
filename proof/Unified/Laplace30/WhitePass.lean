import Unified.Laplace30.OrderSites
import Unified.Laplace30.WhiteTrace
import Unified.Local16.CoefficientGenerator14
import Unified.MildSmoothed
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Local16 Unified.HeatStart
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.WhiteGrid
open Gaussian Shift.Endpoint
universe u
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 180000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {T γ δ : ℝ} {b : Strong.Fixed 2}
    {μ : State} {N : Paths.Process Ω} {v : Paths.Field Ω}

variable {S : ℝ≥0} {Y : DualOrder.GridFamily Ω} {U : State → Paths.Process Ω}

/-- Actual Gaussian grid convergence. Neither a fixed-time density nor
a supplied smooth trace is needed from the original scheme. -/
theorem actual_pass (hS : 0 < S) (ok : RootAux.Admissible 2 γ)
    (hw : DualOrder.WhiteGrids W b γ S Y)
    (u : DualOrder.Physical (.white W) b γ U) :
    DualOrder.GridPass P U S Y := by
  refine ⟨fun k x hx => (grid_positive hS ok hw k x hx).positive,?_,?_⟩
  · intro μ k
    have h := (grid_positive hS ok hw k _ (DualOrder.start_nonneg k μ)).obs
      S ⟨S.coe_nonneg,le_rfl⟩
    exact measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp h
  · intro μ
    obtain ⟨v,hv⟩ := u μ
    change SHEClosed.Actual.Tight.Series.WhitePath W b.scheme γ μ (U μ) v at hv
    have h : ClockRoot.WhiteEquation W b.scheme γ μ (U μ) v :=
      ⟨hv.data,hv.equation⟩
    exact grid_probe hS ok hw h (trace_selected S hv.data)

theorem actual_product (hS : 0 < S) (ok : RootAux.Admissible 2 γ)
    (hw : DualOrder.WhiteGrids W b γ S Y)
    (u : DualOrder.Physical (.white W) b γ U)
    (hc : DualOrder.GridComparison P b ok.lower ok.upper ok.power ok.sub S Y)
    {f : ℝ → ℝ} {L : ℝ} (cf : Continuous f) (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ L) :
    DualOrder.Multiplies (DualOrder.value (DualOrder.laws P U S) f) :=
  u.product ok hS (actual_pass hS ok hw u) hc cf hf hb

end Unified.Laplace30.WhiteGrid
