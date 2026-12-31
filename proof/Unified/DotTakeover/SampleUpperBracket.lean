import Unified.DotTakeover.SampleUpperCenterEvent
import Unified.DotTakeover.SampleUpperRate
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.EarlyWindow (sampleTimes sampleCenters)

local instance : IsFiniteMeasure (volume.restrict sampleTimes) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,sampleTimes,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
local instance : IsFiniteMeasure (volume.restrict sampleCenters) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,sampleCenters,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

def bracket (f : ℝ×ℝ → ℝ) : ℝ := ∫ t in sampleTimes, ∫ x in sampleCenters, f (t,x)

theorem centers_real : (volume : Measure ℝ).real sampleCenters = 4 := by
  rw [Measure.real,sampleCenters,Real.volume_Icc,ENNReal.toReal_ofReal] <;> norm_num

theorem times_real : (volume : Measure ℝ).real sampleTimes = 1/4 := by
  rw [Measure.real,sampleTimes,Real.volume_Icc,ENNReal.toReal_ofReal] <;> norm_num

theorem bounded_read_integrable (f : ℝ×ℝ → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ z, 0≤f z ∧ f z≤C) :
    Integrable f ((volume.restrict sampleTimes).prod (volume.restrict sampleCenters)) := by
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  exact ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hb z).1]; exact (hb z).2

theorem integrate_two_class {A E Osc : ℝ×ℝ → ℝ} {O : ℝ → ℝ}
    (mA : Measurable A) (mE : Measurable E) {B : ℝ}
    (hA : ∀ p, 0≤A p ∧ A p≤B) (hE : ∀ p, 0≤E p ∧ E p≤1)
    {coef Cut Hcoef errHit errOcc R : ℝ}
    (iO : IntegrableOn O sampleTimes) (iOsc : ∀ t∈sampleTimes, IntegrableOn (fun x => Osc (t,x)) sampleCenters)
    (hOsc : ∀ t∈sampleTimes, (∫ x in sampleCenters, Osc (t,x)) ≤ R*O t)
    (hcoef : 0≤coef) (hCut : 0≤Cut) (hH : 0≤Hcoef)
    (hPoint : ∀ t∈sampleTimes, ∀ x∈sampleCenters,
      A (t,x) ≤ coef*(Cut*E (t,x)+Hcoef*Osc (t,x)+errHit)+errOcc) :
    bracket A ≤ coef*(Cut*bracket E+Hcoef*R*(∫ t in sampleTimes, O t)+errHit)+errOcc := by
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
  have iR : Integrable (fun t => Hcoef*R*O t) Λ := iO.const_mul _
  have iPre : Integrable (fun t => Cut*(∫ x in sampleCenters, E (t,x))+Hcoef*R*O t) Λ := (iEt.const_mul Cut).add iR
  have iS : Integrable (fun t => Cut*(∫ x in sampleCenters, E (t,x))+Hcoef*R*O t+4*errHit) Λ :=
    iPre.add (integrable_const _)
  have hi : Integrable (fun t => coef*(Cut*(∫ x in sampleCenters, E (t,x))+Hcoef*R*O t+4*errHit)+4*errOcc) Λ :=
    (iS.const_mul coef).add (integrable_const _)
  unfold bracket
  have h := setIntegral_mono_on iAt hi (measurableSet_Icc : MeasurableSet sampleTimes) htime
  rw [integral_add (iS.const_mul coef) (integrable_const _),integral_const_mul,integral_add iPre (integrable_const _),
    integral_add (iEt.const_mul Cut) iR,integral_const_mul,integral_const_mul,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,times_real] at h
  exact h.trans_eq (by ring)

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.integrate_two_class

