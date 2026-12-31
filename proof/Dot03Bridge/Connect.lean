import Dot03Bridge.Focused
import Unified.DotTakeover.OriginalJumpPaths05

/-! The remaining upstream interface uses only the unit pole on the original
scheme paths. B is fixed for all spaces, starts and coefficients in this universe. -/
open MeasureTheory ProbabilityTheory Filter Topology Set SheTheorem
open Unified Unified.Local16 Unified.Local18.Backward
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

universe v

structure UnitInput (a γ : ℝ) (B : ℝ → ℝ≥0∞) : Prop where
  finite : ∀ q : ℝ, 1 < q → q < a → B q ≠ ∞
  unit : ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {d : ClockRoot.Driver P F a} {b : Scheme a},
    SchemePath d b γ μ X u → UnitClock P F X μ a γ B

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {d : ClockRoot.Driver P F a} {b : Scheme a}
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}

theorem heat_of_path (h : SchemePath d b γ μ X u) :
    ∀ T : ℝ≥0, 0 < T → ∀ x, HeatPath P X T x := by
  intro T ht x
  filter_upwards [nonnegative_heat_jumps h] with ω hω s hs
  exact hω.2.2 T (NNReal.coe_pos.mpr ht) x s (NNReal.coe_lt_coe.mpr hs)

theorem original_white (sol : Gaussian.WeakSolution W γ μ X u) :
    WhitePath W .power γ μ X u := by
  obtain ⟨h,he⟩ := Original05.white_power_equation sol
  exact ⟨sol.admissible,h,he⟩

theorem original_marked (sol : Stable.LocalWeakSolution D γ μ X u) :
    MarkedPath D .power γ μ X u := by
  obtain ⟨h,he⟩ := Original05.marked_power_equation sol
  exact ⟨sol.admissible,h,he⟩

end Dot03Bridge
#print Dot03Bridge.UnitInput
#check @Dot03Bridge.heat_of_path
#print axioms Dot03Bridge.heat_of_path
#print axioms Dot03Bridge.original_white
#print axioms Dot03Bridge.original_marked
