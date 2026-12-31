import Unified.DotTakeover.ContinuumDC.Cell
import Unified.Local16.StrongV8Actual
import Unified.Theory12.OrderedPass

/-! Original input and actual state space. As in the strong solution
theorem, the white branch has α = 2 and A = univ. The marked branch has
1 < α < 2 and an arbitrary bounded interval A. -/

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.ContinuumDC

open Local16 (SchemePath)
open Local16.Strong (Fixed)
open Local16.ClockRoot (Driver)
open SHEClosed.Actual (amplitude)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ : ℝ}

/-- The exact shifted positive part, including the active set indicator. -/
theorem coefficient (b : Fixed a) (γ z r : ℝ) :
    Couple.shifted b.A b.ξ γ z r =
      b.A.indicator (fun _ => (max 0 r + b.ξ)^γ - b.ξ^γ) z := rfl

omit m in
theorem actual_amplitude (b : Fixed a) (hg : 0 ≤ γ) (u : Paths.Field Ω)
    (t : ℝ≥0) (ω : Ω) (z : ℝ) :
    (amplitude b.scheme γ u t ω z : ℝ) =
      Couple.shifted b.A b.ξ γ z (u t ω z) := by
  have hz : 0 ≤ (u t ω z : ℝ) := (u t ω z).val_nonneg
  have hp : 0 ≤ ((u t ω z : ℝ) + b.ξ)^γ - b.ξ^γ :=
    sub_nonneg.mpr (Real.rpow_le_rpow b.pos.le (le_add_of_nonneg_left hz) hg)
  by_cases h : z ∈ b.A
  · simp only [Fixed.scheme, amplitude, h, ite_true, Real.coe_toNNReal _ hp,
      Couple.shifted, Set.indicator_of_mem h, max_eq_right hz]
  · simp [Fixed.scheme, amplitude, h, Couple.shifted]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem admissible {d : Driver P F a} {b : Fixed a} {μ : State}
    {X : Paths.Process Ω} {u : Paths.Field Ω}
    (hx : SchemePath d b.scheme γ μ X u) : Local16.RootAux.Admissible a γ := by
  cases d with
  | white W =>
    change SHEClosed.Actual.Tight.Series.WhitePath W b.scheme γ μ X u at hx
    exact ⟨by norm_num,le_rfl,hx.range.1,hx.range.2⟩
  | @marked δ N =>
    change SHEClosed.Actual.Tight.Series.MarkedPath N b.scheme γ μ X u at hx
    exact ⟨δ.property.1,δ.property.2.le,hx.range.1,hx.range.2⟩

theorem order_pair {d : Driver P F a} {b : Fixed a} {μ ν : State}
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω}
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y w) :
    ∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure :=
  Local16.Strong.pathwise_order (d := d) (b := b) hy hx (by
    rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl)

end Unified.Theory12.ContinuumDC
