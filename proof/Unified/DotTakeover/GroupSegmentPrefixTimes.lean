import Unified.DotTakeover.GroupSegmentUniformTwo
import Unified.Local16.BiasPrefixActualCompensated

/- The scaled deterministic window is exactly the L04 physical prefix
   interval, including its terminal endpoint and both history times. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Couple Unified.Stable
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local17.Physical (FM)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment

theorem prefix_finish {J i l : ℕ} (hi : i < l) (hj : l ≤ J) :
    Window05.time (prefixTime J l) (prefixScale i) (prefixScale (l-i)) =
      prefixTime J (l-1) := by
  rw [← along_time]
  simp only [BiasSegmentGlue.time_eq,BiasSegmentGlue.scale_eq]
  exact finish hi hj

theorem prefix_interval {J i l : ℕ} (hi : i < l) (hj : l ≤ J) :
    along (prefixTime J l) (prefixScale i) '' Icc (0:ℝ) (prefixScale (l-i) : ℝ) =
      Icc (prefixTime J l) (prefixTime J (l-1)) := by
  simp only [BiasSegmentGlue.time_eq,BiasSegmentGlue.scale_eq]
  rw [along_image (scale_pos i) (scale_pos (l-i))]
  exact congrArg (Icc (v J l)) (finish hi hj)

theorem prefix_charge {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {a : ℝ} (Z : Driver P F a) {R : Ω → ℝ≥0 → ℝ → ℝ} {J i l : ℕ} {w : Ω}
    (hi : i < l) (hj : l ≤ J) (hfin : charge a R 0 2 w < ∞) :
    clockIncrement (accrued Z R) J l w =
      (Unified.Tail.clock a (prefixTime J l)
        (Window05.time (prefixTime J l) (prefixScale i) (prefixScale (l-i)))
        (fun t w z => R w t z) w).toReal := by
  rw [prefix_finish hi hj,clockIncrement]
  exact accrued_increment Z (prefixTime_antitone J (Nat.sub_le l 1))
    ((prefixTime_le_one J (l-1)).trans (by norm_num)) hfin

/-- R3's two conversion lemmas only need the sign of the increments
    on the selected mesh. This is already part of the L25 steps event. -/
theorem l04_fourth_of_steps {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {Y : Paths.Process Ω} {A : ℝ≥0 → Ω → ℝ} {J : ℕ} {k c K e p C : ℝ}
    (ha : Adapted F Y) (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w))
    (had : Adapted F A) (ac : Q ≪ P)
    (hsteps : ∀ᵐ w ∂Q, AllSteps Y A k c K w)
    (hr : ∀ l, 1 ≤ l → l ≤ J → Result Q F Y A k c p K C J l)
    (he : 0 < 4*e) (hp : 4*e < p) :
    SegmentFourthInput Q F Y A J k c K e (ENNReal.ofReal (price (unitCost C p) p (4*e))) := by
  refine ⟨fun _ _ _ => BiasSegmentGlue.factor_meas ha hc had,?_⟩
  intro l hl hj G hG
  refine BiasSegmentGlue.moment_event (hr l hl hj) he hp (hc.filter_mono ac.ae_le) ?_ hG
  filter_upwards [hsteps] with w hw
  rw [BiasSegmentGlue.clock_eq]
  exact (hw J l hl hj).1

universe z

/-- The direction of restriction is deliberate. A uniform L28 proof for
    all pairs ordered through two supplies R4 on globally ordered pairs. -/
theorem l04_uniform_input {a γ C : ℝ} (hC : 0 ≤ C)
    (hTail :
    ∀ (Ω : Type z) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (Z : Driver P F a) (ν : FM) (d : ℝ), 0 < d →
      ∀ (π : ProbabilityMeasure ℝ) (μ : FM),
        (μ : Measure ℝ) = (ν : Measure ℝ) + ENNReal.ofReal d • (π : Measure ℝ) →
        ∀ (ξ : ℝ) (hξ : 0 < ξ) (S : Set ℝ) (hS : OrdConnected S)
          (hb : a < 2 → Bornology.IsBounded S) (hf : a = 2 → S = univ)
          (X Y : Paths.Process Ω) (u y : Paths.Field Ω),
          SchemePath Z (.regularized ξ hξ S hS hb hf) γ μ X u →
          SchemePath Z (.regularized ξ hξ S hS hb hf) γ ν Y y →
          (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) →
          BiasedShift.CompensatedTail Z (biased P X Y d)
            (BiasedShift.relativeScheme (.regularized ξ hξ S hS hb hf) γ X Y u y) C) :
    UniformCompensatedInput.{z} a γ := by
  refine ⟨C,hC,?_⟩
  intro Ω m P iP F iF rF Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  exact hTail Ω P F Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy
    (ho.mono fun _ hw t _ => hw t)

end Unified.DotTakeover.Segment
