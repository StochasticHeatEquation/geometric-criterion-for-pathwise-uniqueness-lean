import DotBias6.UnifiedWindow
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace DotBias6
universe z u₁ u₂

variable {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ ξ d : ℝ} {S : Set ℝ} {X Y : Paths.Process Ω} {u y : Paths.Field Ω}
    {μ ν : FiniteMeasure ℝ} {Z : Driver P F α}
    {hξ : 0 < ξ} {hS : OrdConnected S} {hb : α < 2 → Bornology.IsBounded S}
    {hf : α = 2 → S = univ}

open Unified.DotTakeover.Segment
open Unified.Stable
open Unified.Local17.Physical (FM)

variable {a e : ℝ} {J : ℕ}

open SHEClosed.Joint (scaling)

/-- The initial mass gap alone suffices here. In particular this assertion
does not need an initial probability profile or either moment estimate. -/
theorem actual_ordered_growth_inputs {Z : Driver P F a}
    (hrange : BiasedShift.Range a γ)
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) :
    let c := BiasedShift.c a γ
    let p := BiasedShift.cPrime a γ
    let K := BiasedShift.K a γ
    let cost := BiasedShift.resultC a γ (DotBias6.tailFactor a)
    let Q := biased P X Y d
    let A := accrued Z (relative S ξ γ X Y u y)
    IsProbabilityMeasure Q ∧
      (∀ᵐ w ∂Q, AllSteps Y A (scaling a γ) c K w) ∧
      ∀ J l : ℕ, 1 ≤ l → l ≤ J → Result Q F Y A (scaling a γ) c p K cost J l :=
  ordered_growth_inputs (Z := Z) hrange hξ hS hb hf hx hy ho hd he
    (DotBias6.tailFactor_nonneg a) (window_compensated_tail hrange hx hy ho hd he)

#print axioms actual_ordered_growth_inputs
end DotBias6
