import Unified.DotTakeover.OriginalClock05
import Unified.Local16.RegBoundsActual

/-! Original solution interfaces. Only the two branch definitions of
SchemePath are used from RegBoundsActual. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16
open ClockRoot Original05

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {u : Paths.Field Ω}
  {a γ : ℝ} {L : Driver P F a} {c : Scheme a}

theorem SchemePath.original_equation05 (h : SchemePath L c γ μ X u) :
    L.Equation c γ μ X u := by
  cases L with
  | white W =>
    change WhitePath W c γ μ X u at h
    exact ⟨h.data,h.equation⟩
  | marked D =>
    change MarkedPath D c γ μ X u at h
    exact ⟨h.data,h.equation⟩

/-- All finite horizons on one event, including singular and zero starts. -/
theorem regularized_global_clock (h : SchemePath L c γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (∫⁻ p : ℝ × ℝ in Ioo (0:ℝ) (T:ℝ) ×ˢ univ,
        ENNReal.ofReal (|(amplitude c γ u p.1.toNNReal ω p.2 : ℝ)| ^ a)) < ∞ ∧
      IntegrableOn (fun p : ℝ × ℝ => |(amplitude c γ u p.1.toNNReal ω p.2 : ℝ)| ^ a)
        (Ioo (0:ℝ) (T:ℝ) ×ˢ univ) ∧
      Tail.clock a 0 T (scalar (amplitude c γ u)) ω < ∞ :=
  equation_global_clock h.original_equation05

theorem Original05.white_global {W : WhiteNoise P F} {b : Scheme 2}
    (h : WhitePath W b γ μ X u) : Global P 2 (amplitude b γ u) :=
  regularized_global_clock (L:=.white W) (c:=b) (X:=X) (μ:=μ) h

theorem Original05.marked_global {α : Stable.Index} {D : Stable.MarkedPRM α P F} {b : Scheme α.val}
    (h : MarkedPath D b γ μ X u) : Global P α.val (amplitude b γ u) :=
  regularized_global_clock (L:=.marked D) (c:=b) (X:=X) (μ:=μ) h

end Unified.Local16
