import R5Probe
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
open SHEClosed.Actual.Limit (Plane)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData whiteRecord)
variable [IsProbabilityMeasure P] (W : WhiteNoise P F) {w : WhiteData → ℝ}
    {ξ : ℝ} {h : ℝ≥0} {φ : ℝ → ℝ}
theorem charge_change (hξ : 0 < ξ) (hg : 1/2 ≤ γ ∧ γ < 1)
    (s : ℝ≥0) (hh : 0 < h) (x : ℝ) {G : Filtration ℝ≥0 m}
    (hp : PredictableField G (tested ξ γ Y (Zoom.pullTest h x φ)))
    (hf : IsTest φ) (t : ℝ≥0) (ω : Ω)
    (hi : IntegrableOn (fun p => probe ξ γ Y (Zoom.pullTest h x φ) ω p * unitCell (boxCut s hh x) p)
      (untilTime (h*t)) volume) :
    let k := Physical.powerIndex 2 γ
    let v := atZoom W w h k x Y
    ∀ (mv : Measurable v), IsFiniteMeasure (whiteCharge ((h:ℝ)^(-k)*ξ) γ mv ω) →
      sourceTest (finiteVersion (whiteCharge ((h:ℝ)^(-k)*ξ) γ mv)) (block 0 t φ) ω =
        {w' | 0 < w (whiteRecord W w')}.indicator (scaled h k x ξ γ Y (boxCut s hh x) φ t) ω := by
  intro k v mv hi'
  have hg' : 0 ≤ γ := by linarith [hg.1]
  rw [white_source_integral mv (atZoom_nonneg W w h k x Y) (by positivity) hg' ω hi' t hf]
  by_cases hw : 0 < w (whiteRecord W ω)
  swap
  · simp [v,atZoom,hw,Gate.active]
  rw [indicator_of_mem (show ω ∈ {w' | 0 < w (whiteRecord W w')} from hw)]
  let K := probe ξ γ Y (Zoom.pullTest h x φ) ω
  let J := (untilTime (h*t)).indicator K
  have mK : Measurable K := probe_meas hp ω
  have mJ : Measurable J := mK.indicator (measurable_fst measurableSet_Ioc)
  calc
    _ = ∫ p in normalized, (4 * ((h:ℝ)^(-k))^γ) * J (dil h x p) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet normalized from
        measurableSet_Icc.prod measurableSet_Icc)] with p hp'
      exact probe_change W hh k x hξ.le γ Y φ ω hw t hp'
    _ = (4 * ((h:ℝ)^(-k))^γ) * (Zoom.weight h).toReal *
        ∫ p in (boxCut s hh x).carrier, J p := by
      rw [integral_const_mul,change_box s hh x mJ,← mul_assoc]
    _ = _ := by
      rw [← box_coeff s hh x hg.2]
      change (h:ℝ)^(-k-1/2) * (Real.sqrt 2 / Real.sqrt (volume.real (boxCut s hh x).carrier)) *
        (∫ p in (boxCut s hh x).carrier, J p) =
        (h:ℝ)^(-k-1/2) * (Real.sqrt 2 * (∫ r in Ioc (0:ℝ) ((h*t:ℝ≥0):ℝ),
            ∫ y : ℝ, K (r,y) * unitCell (boxCut s hh x) (r,y)))
      rw [cell_integral (h*t) (boxCut s hh x) K hi,mul_assoc]

end DotCM.Fields
#check @DotCM.Fields.charge_change
#print axioms DotCM.Fields.charge_change
