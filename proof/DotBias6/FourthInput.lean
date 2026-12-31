import DotBias6.WindowSegments
import Unified.DotTakeover.GroupSegmentL04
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

theorem actual_uniform_prefix_input {a γ : ℝ} (h : BiasedShift.Range a γ) :
    UniformCompensatedInput.{z} a γ :=
  l04_uniform_input (DotBias6.tailFactor_nonneg a) (original_through_two h)

theorem actual_interval_fourth {Z : Driver P F a}
    (hrange : BiasedShift.Range a γ)
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (he₀ : 0 < 4*e) (hep : 4*e < BiasedShift.cPrime a γ) :
    SegmentFourthInput (Bias.law P (ratio X Y d) 2) F Y
      (accrued Z (relative S ξ γ X Y u y)) J (growthHeightExponent a γ)
      (BiasedShift.c a γ) (BiasedShift.K a γ) e
      (ENNReal.ofReal (Unified.DotTakeover.Segment.price (Unified.DotTakeover.Segment.unitCost (BiasedShift.resultC a γ (DotBias6.tailFactor a))
        (BiasedShift.cPrime a γ)) (BiasedShift.cPrime a γ) (4*e))) := by
  exact l04_interval_fourth (Z := Z) hrange hξ hS hb hf hx hy ho hd he
    (DotBias6.tailFactor_nonneg _) (window_compensated_tail hrange hx hy ho hd he) he₀ hep

theorem actual_stable_fourth {α : Stable.Index} {N : MarkedPRM α P F}
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : α.val < 2 → Bornology.IsBounded S) (hf : α.val = 2 → S = univ)
    (hx : MarkedPath N (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : MarkedPath N (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (he₀ : 0 < 4*e) (hep : 4*e < BiasedShift.cPrime α.val γ) :
    SegmentFourthInput (Bias.law P (ratio X Y d) 2) F Y
      (stableGrowthClock α S ξ γ X Y u y) J (growthHeightExponent α.val γ)
      (BiasedShift.c α.val γ) (BiasedShift.K α.val γ) e
      (ENNReal.ofReal (Unified.DotTakeover.Segment.price (Unified.DotTakeover.Segment.unitCost (BiasedShift.resultC α.val γ (DotBias6.tailFactor α.val))
        (BiasedShift.cPrime α.val γ)) (BiasedShift.cPrime α.val γ) (4*e))) := by
  have h : BiasedShift.Range α.val γ := ⟨α.property.1,α.property.2.le,hg,hg'⟩
  exact l04_stable_fourth (N := N) hg hg' hξ hS hb hf hx hy ho hd he
    (DotBias6.tailFactor_nonneg _) (window_compensated_tail (Z := .marked N) (hξ := hξ) (hS := hS) (hb := hb) (hf := hf) h hx hy ho hd he) he₀ hep

theorem actual_white_fourth {W : WhiteNoise P F}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hξ : 0 < ξ)
    (hx : WhitePath W (.regularized ξ hξ univ ordConnected_univ
      (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ univ ordConnected_univ
      (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (he₀ : 0 < 4*e) (hep : 4*e < BiasedShift.cPrime 2 γ) :
    SegmentFourthInput (Bias.law P (ratio X Y d) 2) F Y
      (DotBias6.whiteClock univ ξ γ X Y u y 2) J (growthHeightExponent 2 γ)
      (BiasedShift.c 2 γ) (BiasedShift.K 2 γ) e
      (ENNReal.ofReal (Unified.DotTakeover.Segment.price (Unified.DotTakeover.Segment.unitCost (BiasedShift.resultC 2 γ (DotBias6.tailFactor 2))
        (BiasedShift.cPrime 2 γ)) (BiasedShift.cPrime 2 γ) (4*e))) := by
  have h : BiasedShift.Range 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  exact l04_white_fourth (W := W) hg hg' hξ hx hy ho hd he
    (DotBias6.tailFactor_nonneg _) (window_compensated_tail (Z := .white W) (hξ := hξ) (hS := ordConnected_univ)
      (hb := fun h => (lt_irrefl _ h).elim) (hf := fun _ => rfl) h hx hy ho hd he) he₀ hep

#print axioms actual_uniform_prefix_input
#print axioms actual_interval_fourth
#print axioms actual_stable_fourth
#print axioms actual_white_fourth
end DotBias6
