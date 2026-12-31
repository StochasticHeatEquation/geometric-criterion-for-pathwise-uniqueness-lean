import Unified.DotTakeover.SampleUpperBracket
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.EarlyWindow (sampleTimes sampleCenters)

theorem integral_upper_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A E O : Ω → ℝ} (iA : Integrable A μ) (iE : Integrable E μ)
    (hA : ∀ᵐ w ∂μ, 0≤A w) (hE : ∀ᵐ w ∂μ, 0≤E w) (hO : ∀ᵐ w ∂μ, 0≤O w)
    {C D R K : ℝ} (hC : 0≤C) (hD : 0≤D) (hR : 0≤R) (hK : 0≤K)
    (hOsc : (∫⁻ w, ENNReal.ofReal (O w) ∂μ) ≤ ENNReal.ofReal K)
    (hpoint : ∀ᵐ w ∂μ, A w ≤ C*E w+D*O w+R) :
    (∫ w, A w ∂μ) ≤ C*(∫ w, E w ∂μ)+D*K+R*μ.real univ := by
  have hp : ∀ᵐ w ∂μ, ENNReal.ofReal (A w) ≤
      ENNReal.ofReal C*ENNReal.ofReal (E w)+ENNReal.ofReal D*ENNReal.ofReal (O w)+ENNReal.ofReal R := by
    filter_upwards [hpoint,hE,hO] with w hw he ho
    have h := ENNReal.ofReal_le_ofReal hw
    rwa [ENNReal.ofReal_add (add_nonneg (mul_nonneg hC he) (mul_nonneg hD ho)) hR,
      ENNReal.ofReal_add (mul_nonneg hC he) (mul_nonneg hD ho),ENNReal.ofReal_mul hC,ENNReal.ofReal_mul hD] at h
  have h := lintegral_mono_ae hp
  rw [lintegral_add_right _ measurable_const,lintegral_add_left'
    (iE.aemeasurable.ennreal_ofReal.const_mul _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const,
    ← ofReal_integral_eq_lintegral_ofReal iA hA,← ofReal_integral_eq_lintegral_ofReal iE hE] at h
  have ho' : ENNReal.ofReal D*(∫⁻ w, ENNReal.ofReal (O w) ∂μ) ≤ ENNReal.ofReal D*ENNReal.ofReal K := by gcongr
  have h' := h.trans (add_le_add (add_le_add le_rfl ho') le_rfl)
  have hm : ENNReal.ofReal (μ.real univ) = μ univ := ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [← hm,← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul hD,← ENNReal.ofReal_mul hR,
    ← ENNReal.ofReal_add (mul_nonneg hC (integral_nonneg_of_ae hE)) (mul_nonneg hD hK),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hC (integral_nonneg_of_ae hE)) (mul_nonneg hD hK)) (mul_nonneg hR measureReal_nonneg)] at h'
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hA),ENNReal.toReal_ofReal
    (add_nonneg (add_nonneg (mul_nonneg hC (integral_nonneg_of_ae hE)) (mul_nonneg hD hK)) (mul_nonneg hR measureReal_nonneg))] at hh
  exact hh

local instance : IsFiniteMeasure (volume.restrict sampleTimes) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,sampleTimes,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
local instance : IsFiniteMeasure (volume.restrict sampleCenters) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,sampleCenters,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

theorem integrate_two_class_lintegral {A E Osc : ℝ×ℝ → ℝ} {O : ℝ → ℝ}
    (mA : Measurable A) (mE : Measurable E) {B : ℝ}
    (hA : ∀ p, 0≤A p ∧ A p≤B) (hE : ∀ p, 0≤E p ∧ E p≤1)
    {coef Cut Hcoef errHit errOcc R : ℝ}
    {K : ℝ} (hK : 0≤K) (hO : ∀ t, 0≤O t) (hOint : (∫⁻ t in sampleTimes, ENNReal.ofReal (O t)) ≤ ENNReal.ofReal K) (iOsc : ∀ t∈sampleTimes, IntegrableOn (fun x => Osc (t,x)) sampleCenters)
    (hOsc : ∀ t∈sampleTimes, (∫ x in sampleCenters, Osc (t,x)) ≤ R*O t)
    (hcoef : 0≤coef) (hCut : 0≤Cut) (hH : 0≤Hcoef) (hR : 0≤R) (hErrHit : 0≤errHit) (hErrOcc : 0≤errOcc)
    (hPoint : ∀ t∈sampleTimes, ∀ x∈sampleCenters,
      A (t,x) ≤ coef*(Cut*E (t,x)+Hcoef*Osc (t,x)+errHit)+errOcc) :
    bracket A ≤ coef*(Cut*bracket E+Hcoef*R*K+errHit)+errOcc := by
  let Λ := volume.restrict sampleTimes
  let Ξ := volume.restrict sampleCenters
  letI : IsFiniteMeasure Λ := by dsimp [Λ]; infer_instance
  letI : IsFiniteMeasure Ξ := by dsimp [Ξ]; infer_instance
  have iA := bounded_read_integrable A mA hA
  have iE := bounded_read_integrable E mE hE
  have iAx (t : ℝ) : Integrable (fun x => A (t,x)) Ξ := by
    apply (integrable_const B).mono' (mA.comp measurable_prodMk_left).aestronglyMeasurable
    exact ae_of_all _ fun x => by change ‖A (t,x)‖ ≤ B; rw [Real.norm_of_nonneg (hA (t,x)).1]; exact (hA (t,x)).2
  have iEx (t : ℝ) : Integrable (fun x => E (t,x)) Ξ := by
    apply (integrable_const (1:ℝ)).mono' (mE.comp measurable_prodMk_left).aestronglyMeasurable
    exact ae_of_all _ fun x => by change ‖E (t,x)‖ ≤ 1; rw [Real.norm_of_nonneg (hE (t,x)).1]; exact (hE (t,x)).2
  have htime (t : ℝ) (ht : t∈sampleTimes) :
      (∫ x in sampleCenters, A (t,x)) ≤ coef*(Cut*(∫ x in sampleCenters, E (t,x))+Hcoef*R*O t+4*errHit)+4*errOcc := by
    have hix : Integrable (fun x => coef*(Cut*E (t,x)+Hcoef*Osc (t,x)+errHit)+errOcc) Ξ :=
      ((((iEx t).const_mul Cut).add ((iOsc t ht).const_mul Hcoef)).add (integrable_const errHit)).const_mul coef |>.add (integrable_const errOcc)
    have hi := setIntegral_mono_on (iAx t) hix (measurableSet_Icc : MeasurableSet sampleCenters) (hPoint t ht)
    have iSum : Integrable (fun x => Cut*E (t,x)+Hcoef*Osc (t,x)+errHit) Ξ :=
      (((iEx t).const_mul Cut).add ((iOsc t ht).const_mul Hcoef)).add (integrable_const _)
    have iPre : Integrable (fun x => Cut*E (t,x)+Hcoef*Osc (t,x)) Ξ :=
      ((iEx t).const_mul Cut).add ((iOsc t ht).const_mul Hcoef)
    rw [integral_add (iSum.const_mul coef) (integrable_const errOcc),integral_const_mul,integral_add iPre (integrable_const errHit),
      integral_add ((iEx t).const_mul Cut) ((iOsc t ht).const_mul Hcoef),integral_const_mul,integral_const_mul,
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,centers_real] at hi
    have ho := mul_le_mul_of_nonneg_left (hOsc t ht) hH
    exact hi.trans (by nlinarith only [mul_le_mul_of_nonneg_left ho hcoef])
  have iAt : Integrable (fun t => ∫ x in sampleCenters, A (t,x)) Λ := iA.integral_prod_left
  have iEt : Integrable (fun t => ∫ x in sampleCenters, E (t,x)) Λ := iE.integral_prod_left
  have hann : ∀ᵐ t ∂Λ, 0 ≤ ∫ x in sampleCenters, A (t,x) := ae_of_all _ fun t => integral_nonneg fun x => (hA (t,x)).1
  have henn : ∀ᵐ t ∂Λ, 0 ≤ ∫ x in sampleCenters, E (t,x) := ae_of_all _ fun t => integral_nonneg fun x => (hE (t,x)).1
  have hpt : ∀ᵐ t ∂Λ, (∫ x in sampleCenters, A (t,x)) ≤
      (coef*Cut)*(∫ x in sampleCenters, E (t,x))+(coef*Hcoef*R)*O t+(4*coef*errHit+4*errOcc) := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet sampleTimes)] with t ht
    exact (htime t ht).trans_eq (by ring)
  have h := integral_upper_lintegral iAt iEt hann henn (ae_of_all _ hO)
    (mul_nonneg hcoef hCut) (mul_nonneg (mul_nonneg hcoef hH) hR) (by positivity) hK hOint hpt
  change (∫ t in sampleTimes, ∫ x in sampleCenters, A (t,x)) ≤ _ at h
  have hΛ : Λ.real univ = 1/4 := by rw [Measure.real,show Λ univ = (volume:Measure ℝ) sampleTimes by simp [Λ],← Measure.real,times_real]
  rw [hΛ] at h
  unfold bracket
  exact h.trans_eq (by ring)

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.integral_upper_lintegral
#print axioms Unified.DotTakeover.SampleUpper.integrate_two_class_lintegral

