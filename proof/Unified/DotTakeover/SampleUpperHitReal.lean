import Unified.DotTakeover.SampleUpperL01Bridge
import Unified.DotTakeover.SampleUpperActualBracket
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
open SHEG14.FirstHit (PaperGrid sampleGrid sampleTerminal meshSize samplingTau samplingTau_eq samplingDelta
  samplingEta samplingCount_mul_le samplingUnit samplingUnit_pos meshSize_le_one samplingS1
  sampleE sampleG sampleW sampleH innerBall outerBall fullBall testOne first hit hitWeight
  hitWeight_first hitWeight_miss hitWeight_le_one oscLog sampleH_meas sampleGrid_mono first_meas)
open Unified.Local16.Window05 (k massPower)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

theorem paper_hit_real {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {X Y : Paths.Process Ω}
    (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure)
    (g : PaperGrid) (ht : 5/4≤g.t) (hD0 : 4≤g.D0)
    (α γ m0 x R H0 c0 C0 C1 A err : ℝ) (hA : 0≤A) (he : 0≤err)
    (hBound : (∫⁻ w, hitWeight (g.H α γ X Y x R H0 c0 C0 C1 A) (sampleW X Y (g.v (massPower α γ)) x R g.q) w ∂Q) ≤
      4*(∫⁻ w in oscLog (ratio X Y m0) (g.s1+g.q) g.T,
          normalized X Y g.T (testOne (outerBall x R g.q)) w ∂Q)+ENNReal.ofReal err) :
    let u := (g.q:ℝ)
    let h := (meshSize g.i:ℝ)
    let a := massPower α γ
    (∫ w, largeWeight X Y h u (k α γ) g.bStar H0 c0 C0 C1 R
      (A*u^g.bStar*(tau u)^(-a)) (g.Δ a) (g.J a) g.t x w ∂Q) ≤
      4*oscRead Q X Y m0 h u R (g.t,x)+err := by
  intro u h a
  let H := g.H α γ X Y x R H0 c0 C0 C1 A
  let V := sampleW X Y (g.v a) x R g.q
  let O := oscLog (ratio X Y m0) (g.s1+g.q) g.T
  let B := outerBall x R g.q
  let f := fun w => normalized X Y g.T (testOne B) w
  have hHV : ∀ i, MeasurableSet[F (g.v a i)] (H i) := by
    intro i
    unfold H PaperGrid.H
    exact sampleH_meas hx hy ho (fun j => by unfold PaperGrid.v sampleGrid; exact (show g.s1≤g.s1+g.q from le_self_add).trans le_self_add) i
  have hmono : Monotone (g.v a) := sampleGrid_mono _ _ _ _
  have hfirst : ∀ i, MeasurableSet (first H i) := fun i => F.le _ _ (first_meas hmono hHV i)
  have hV (i : Fin (g.J a)) (w : Ω) : V i w=piMass X Y (g.v a i) (innerBall x R g.q) w :=
    normalized_testOne_eq X Y _ measurableSet_ball w
  have mV (i : Fin (g.J a)) : Measurable (V i) := by
    rw [show V i = piMass X Y (g.v a i) (innerBall x R g.q) from funext fun w => hV i w]
    exact (piMass_meas hx hy ho _ measurableSet_ball).mono (F.le _) le_rfl
  have mW : Measurable (hitWeight H V) := by
    unfold hitWeight
    exact Finset.measurable_sum _ fun i _ => (mV i).indicator (hfirst i)
  have hW : ∀ w, hitWeight H V w≤1 := hitWeight_le_one V fun i w => (hV i w).trans_le (piMass_le_one X Y _ _ w)
  have heq : (fun w => largeWeight X Y h u (k α γ) g.bStar H0 c0 C0 C1 R
      (A*u^g.bStar*(tau u)^(-a)) (g.Δ a) (g.J a) g.t x w) =
      (fun w => (hitWeight H V w).toReal) := funext fun w => paper_weight_bridge g ht hD0 α γ X Y x R H0 c0 C0 C1 A hA w
  rw [heq,integral_toReal mW.aemeasurable (ae_of_all _ fun w => (hW w).trans_lt ENNReal.one_lt_top)]
  have hf (w : Ω) : f w = piMass X Y g.T B w := normalized_testOne_eq X Y _ measurableSet_ball w
  have mf : Measurable f := by
    rw [show f = piMass X Y g.T B from funext hf]
    exact (piMass_meas hx hy ho _ measurableSet_ball).mono (F.le _) le_rfl
  have hf1 (w : Ω) : f w≤1 := (hf w).trans_le (piMass_le_one X Y _ _ w)
  have hF : (∫⁻ w in O, f w ∂Q) ≤ 1 := by
    calc
      _ ≤ ∫⁻ w, (1:ℝ≥0∞) ∂Q :=
        lintegral_mono' Measure.restrict_le_self (fun w => hf1 w)
      _ = 1 := by simp
  change (∫⁻ w, hitWeight H V w ∂Q).toReal ≤ _
  have hfin : 4*(∫⁻ w in O, f w ∂Q)+ENNReal.ofReal err ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hF.trans_lt ENNReal.one_lt_top).ne,ENNReal.ofReal_ne_top⟩
  have hl := ENNReal.toReal_mono hfin hBound
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hF.trans_lt ENNReal.one_lt_top).ne) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal he] at hl
  norm_num at hl
  have ht' := paper_time_eq g ht
  have hO : O = oscEvent X Y m0 h u g.t := by
    unfold O oscEvent
    rw [oscLog_eq,ht'.2.1,ht'.2.2]
  have hf' : (∫ w in O, (f w).toReal ∂Q) = oscRead Q X Y m0 h u R (g.t,x) := by
    unfold oscRead
    rw [← hO,ht'.2.2]
    simp_rw [hf,B,outerBall]
    rfl
  rw [← integral_toReal mf.aemeasurable (ae_of_all _ fun w => (hf1 w).trans_lt ENNReal.one_lt_top),hf'] at hl
  exact hl

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.paper_hit_real

