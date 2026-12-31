import Unified.Local16.BiasSegmentEvent
import Unified.DotTakeover.GroupSegmentUniform
import Unified.Local16.BiasPrefixWhiteActual
import Unified.Local16.WeakBiasedPrefixFull

open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem Real
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.ClockRoot (Driver)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
namespace BiasSegmentGlue
open Unified.DotTakeover
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Y X : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {J l : ℕ}
    {γ ξ d α c K e p C : ℝ} {A : Set ℝ}
    {hξ : 0 < ξ} {hI : A.OrdConnected} {hA : α < 2 → Bornology.IsBounded A} {hF : α = 2 → A = univ}
    {Z : Driver P F α}

theorem fourth_clock_congr {Q : Measure Ω} {B B' : ℝ≥0 → Ω → ℝ} {k : ℝ} {D : ℝ≥0∞}
    (h : ∀ t ≤ (2:ℝ≥0), ∀ w, B t w = B' t w) (hR : SegmentFourthInput Q F Y B J k c K e D) :
    SegmentFourthInput Q F Y B' J k c K e D := by
  have he (l : ℕ) : segmentFactor Y B J k c K l = segmentFactor Y B' J k c K l := by
    funext w
    have d : clockIncrement B J l w = clockIncrement B' J l w := by
      unfold clockIncrement
      rw [h _ ((prefixTime_le_one J _).trans (by norm_num)),
          h _ ((prefixTime_le_one J _).trans (by norm_num))]
    simp only [segmentFactor,d]
  refine ⟨fun l hl hj => he l ▸ hR.1 l hl hj,fun l hl hj G hG => ?_⟩
  simp_rw [← he l]
  exact hR.2 l hl hj G hG

theorem actual_fourth
    (hx : SchemePath Z (.regularized ξ hξ A hI hA hF) γ μ X u)
    (hy : SchemePath Z (.regularized ξ hξ A hI hA hF) γ ν Y v)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0 < d) (hmass : (μ.mass:ℝ) - (ν.mass:ℝ) = d)
    (he : 0 < 4*e) (hp : 4*e < p)
    (hs : ∀ l, 1 ≤ l → l ≤ J → Segment.Result (Segment.biased P X Y d) F Y
        (Segment.accrued Z (relative A ξ γ X Y u v)) (SHEClosed.Joint.scaling α γ) c p K C J l) :
    SegmentFourthInput (Segment.biased P X Y d) F Y (Segment.accrued Z (relative A ξ γ X Y u v))
      J (growthHeightExponent α γ) c K e (ENNReal.ofReal (Segment.price (Segment.unitCost C p) p (4*e))) := by
  letI : IsProbabilityMeasure (Segment.biased P X Y d) := Segment.normalized hx hy ho hd hmass
  have ux := Segment.path_data hx
  have uy := Segment.path_data hy
  have ad := Segment.accrued_adapted Z (Segment.relative_meas (ξ:=ξ) (γ:=γ) hI.measurableSet ux.adapted uy.adapted ux.predictable uy.predictable)
  have mono := (Segment.bias_clock hξ hI hA hF hx hy ho hd hmass).mono fun w hw => hw.2
  exact fourth_input uy.adapted uy.cadlag ad (withDensity_absolutelyContinuous _ _) mono hs he hp

theorem white_accrued_eq {W : WhiteNoise P F} (t : ℝ≥0) (ht : t ≤ 2) (w : Ω) :
    Segment.accrued (.white W) (relative univ ξ γ X Y u v) t w =
      DotBias6.whiteClock univ ξ γ X Y u v 2 t w := by
  unfold Segment.accrued DotBias6.whiteClock realEnergy
  rw [min_eq_left ht]
  rfl

theorem stable_accrued_eq {a : Stable.Index} {D : MarkedPRM a P F} (t : ℝ≥0) (ht : t ≤ 2) (w : Ω) :
    Segment.accrued (.marked D) (relative A ξ γ X Y u v) t w =
      stableGrowthClock a A ξ γ X Y u v t w := by
  unfold Segment.accrued stableGrowthClock
  rw [min_eq_left ht]

#print axioms fourth_clock_congr
#print axioms actual_fourth
#print axioms white_accrued_eq
#print axioms stable_accrued_eq
end BiasSegmentGlue
end Unified.Local16
