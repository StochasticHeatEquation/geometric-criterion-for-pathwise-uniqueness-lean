import Unified.DotTakeover.GroupSegmentPrefixTimes

/- Supply the actual L04 SegmentFourthInput using only simultaneous
   order through time two and the L28 tail on the given biased pair.
   The exponent e remains free so R4 can use its segment_small_power. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local17.Physical (FM)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ ξ d C D x : ℝ} {S : Set ℝ}
    {X Y : Paths.Process Ω} {u y : Paths.Field Ω} {μ ν : FM}
    {e : ℝ} {J : ℕ}
variable [F.IsComplete P] [F.IsRightContinuous]

theorem l04_interval_fourth {Z : Driver P F a}
    (hrange : BiasedShift.Range a γ)
    (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
    (hx : SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (hC : 0 ≤ C)
    (hTail : BiasedShift.CompensatedTail Z (biased P X Y d)
      (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y) C)
    (he₀ : 0 < 4*e) (hep : 4*e < BiasedShift.cPrime a γ) :
    SegmentFourthInput (Bias.law P (ratio X Y d) 2) F Y
      (accrued Z (relative S ξ γ X Y u y)) J (growthHeightExponent a γ)
      (BiasedShift.c a γ) (BiasedShift.K a γ) e
      (ENNReal.ofReal (price (unitCost (BiasedShift.resultC a γ C)
        (BiasedShift.cPrime a γ)) (BiasedShift.cPrime a γ) (4*e))) := by
  obtain ⟨hQ,hsteps,results⟩ := ordered_growth_inputs hrange hξ hS hb hf hx hy ho hd he hC hTail
  letI : IsProbabilityMeasure (biased P X Y d) := hQ
  letI : IsProbabilityMeasure (Bias.law P (ratio X Y d) 2) := hQ
  have ux := path_data hx
  have uy := path_data hy
  have had : Adapted F (accrued Z (relative S ξ γ X Y u y)) :=
    accrued_adapted Z (relative_meas hS.measurableSet ux.adapted uy.adapted
      ux.predictable uy.predictable)
  have ac : biased P X Y d ≪ P := withDensity_absolutelyContinuous _ _
  exact l04_fourth_of_steps uy.adapted uy.cadlag had ac hsteps (results J) he₀ hep

theorem l04_stable_fourth {α : Stable.Index} {N : MarkedPRM α P F}
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hξ : 0 < ξ) (hS : OrdConnected S)
    (hb : α.val < 2 → Bornology.IsBounded S) (hf : α.val = 2 → S = univ)
    (hx : MarkedPath N (.regularized ξ hξ S hS hb hf) γ μ X u)
    (hy : MarkedPath N (.regularized ξ hξ S hS hb hf) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) (hC : 0 ≤ C)
    (hTail : BiasedShift.CompensatedTail (.marked N) (biased P X Y d)
      (BiasedShift.relativeScheme (α:=α.val) (.regularized ξ hξ S hS hb hf) γ X Y u y) C)
    (he₀ : 0 < 4*e) (hep : 4*e < BiasedShift.cPrime α.val γ) :
    SegmentFourthInput (Bias.law P (ratio X Y d) 2) F Y
      (stableGrowthClock α S ξ γ X Y u y) J (growthHeightExponent α.val γ)
      (BiasedShift.c α.val γ) (BiasedShift.K α.val γ) e
      (ENNReal.ofReal (price (unitCost (BiasedShift.resultC α.val γ C)
        (BiasedShift.cPrime α.val γ)) (BiasedShift.cPrime α.val γ) (4*e))) := by
  have hr : BiasedShift.Range α.val γ := ⟨α.property.1,α.property.2.le,hg,hg'⟩
  have h := l04_interval_fourth (J:=J) (Z:=.marked N) (μ:=μ) (ν:=ν) hr
    hξ hS hb hf hx hy ho hd he hC hTail he₀ hep
  exact BiasSegmentGlue.fourth_clock_congr (B':=stableGrowthClock α S ξ γ X Y u y)
    (fun t ht w => BiasSegmentGlue.stable_accrued_eq (D:=N) t ht w) h

theorem l04_white_fourth {W : WhiteNoise P F}
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hξ : 0 < ξ)
    (hx : WhitePath W (.regularized ξ hξ univ ordConnected_univ
      (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ univ ordConnected_univ
      (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)) γ ν Y y)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass:ℝ) - (ν.mass:ℝ) = d) (hC : 0 ≤ C)
    (hTail : BiasedShift.CompensatedTail (.white W) (biased P X Y d)
      (BiasedShift.relativeScheme (α:=2) (.regularized ξ hξ univ ordConnected_univ
        (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)) γ X Y u y) C)
    (he₀ : 0 < 4*e) (hep : 4*e < BiasedShift.cPrime 2 γ) :
    SegmentFourthInput (Bias.law P (ratio X Y d) 2) F Y
      (DotBias6.whiteClock univ ξ γ X Y u y 2) J (growthHeightExponent 2 γ)
      (BiasedShift.c 2 γ) (BiasedShift.K 2 γ) e
      (ENNReal.ofReal (price (unitCost (BiasedShift.resultC 2 γ C)
        (BiasedShift.cPrime 2 γ)) (BiasedShift.cPrime 2 γ) (4*e))) := by
  have hr : BiasedShift.Range 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  have h := l04_interval_fourth (J:=J) (Z:=.white W) (μ:=μ) (ν:=ν) hr
    hξ ordConnected_univ (fun h => (lt_irrefl _ h).elim) (fun _ => rfl)
    hx hy ho hd he hC hTail he₀ hep
  exact BiasSegmentGlue.fourth_clock_congr (B':=DotBias6.whiteClock univ ξ γ X Y u y 2)
    (fun t ht w => BiasSegmentGlue.white_accrued_eq (W:=W) t ht w) h

end Unified.DotTakeover.Segment
