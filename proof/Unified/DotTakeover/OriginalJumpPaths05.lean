import Unified.DotTakeover.OriginalClockPaths05
import Unified.DotTakeover.OriginalHeat05

/-! Read the original paper path records. There is no assumption about a
terminal law, a true martingale, a noise clock or a chosen version of u. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16
open Gaussian ClockRoot Original05
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {γ a : ℝ}
  {α : Stable.Index} {D : Stable.MarkedPRM α P F} {W : WhiteNoise P F}
  {L : Driver P F a} {c : Scheme a} {f : ℝ → ℝ}

theorem scalar_heat_jumps (h : SchemePath L c γ μ X u) (hf : IsTest f) (hs : ∀ y, 0 ≤ f y) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      0 ≤ pair (X t ω) f - Function.leftLim (fun s => pair (X s ω) f) t ∧
      pair (Function.leftLim (fun s => X s ω) t) f ≤ pair (X t ω) f :=
  equation_scalar h.original_equation05 hf hs

theorem nonnegative_heat_jumps (h : SchemePath L c γ μ X u) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) ∧
      (∀ s : ℝ≥0, 0 < s → ∃ Δ : FiniteMeasure ℝ,
        Δ.toMeasure + (Function.leftLim (fun t => X t ω) s).toMeasure = (X s ω).toMeasure ∧
        ∀ R : ℝ, (s:ℝ) < R → ∀ x : ℝ,
          probe (fun t => X t ω) R x s - Function.leftLim (probe (fun t => X t ω) R x) s =
            HeatStart.evolve Δ (R-s) x) ∧
      ∀ R : ℝ, 0 < R → ∀ x : ℝ, ∀ s : ℝ≥0, (s:ℝ) < R →
        ContinuousWithinAt (probe (fun t => X t ω) R x) (Ioi s) s ∧
        (0 < s → Function.leftLim (probe (fun t => X t ω) R x) s ≤ probe (fun t => X t ω) R x s) :=
  equation_heat h.original_equation05

namespace Original05

theorem white_scalar {b : Scheme 2} (h : WhitePath W b γ μ X u)
    (hf : IsTest f) (hs : ∀ y, 0 ≤ f y) : Scalar P X f :=
  scalar_heat_jumps (L:=.white W) (c:=b) (γ:=γ) (μ:=μ) (u:=u) h hf hs

theorem marked_scalar {b : Scheme α.val} (h : MarkedPath D b γ μ X u)
    (hf : IsTest f) (hs : ∀ y, 0 ≤ f y) : Scalar P X f :=
  scalar_heat_jumps (L:=.marked D) (c:=b) (γ:=γ) (μ:=μ) (u:=u) h hf hs

theorem white_heat {b : Scheme 2} (h : WhitePath W b γ μ X u) : HeatIncrements P X :=
  nonnegative_heat_jumps (L:=.white W) (c:=b) (γ:=γ) (μ:=μ) (u:=u) h

theorem marked_heat {b : Scheme α.val} (h : MarkedPath D b γ μ X u) : HeatIncrements P X :=
  nonnegative_heat_jumps (L:=.marked D) (c:=b) (γ:=γ) (μ:=μ) (u:=u) h

theorem white_weak (h : Gaussian.WeakSolution W γ μ X u) :
    (∀ f, IsTest f → (∀ y, 0 ≤ f y) → Scalar P X f) ∧ HeatIncrements P X :=
  ⟨fun _ => equation_scalar (L:=.white W) (c:=.power) (γ:=γ) (μ:=μ) (u:=u) (white_power_equation h),
    equation_heat (L:=.white W) (c:=.power) (γ:=γ) (μ:=μ) (u:=u) (white_power_equation h)⟩

theorem marked_weak (h : Stable.LocalWeakSolution D γ μ X u) :
    (∀ f, IsTest f → (∀ y, 0 ≤ f y) → Scalar P X f) ∧ HeatIncrements P X :=
  ⟨fun _ => equation_scalar (L:=.marked D) (c:=.power) (γ:=γ) (μ:=μ) (u:=u) (marked_power_equation h),
    equation_heat (L:=.marked D) (c:=.power) (γ:=γ) (μ:=μ) (u:=u) (marked_power_equation h)⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem primitive_weak (h : Stable.WeakSolution D γ μ X u) :
    (∀ f, IsTest f → (∀ y, 0 ≤ f y) → Scalar P X f) ∧ HeatIncrements P X :=
  ⟨fun f hf hs => scalar_marked h.paths.cadlag h.paths.predictable hf hs (h.equation f hf),
    (marked_positive h.paths.cadlag h.paths.predictable h.equation).heat⟩

end Original05
end Unified.Local16
