import Unified.DotTakeover.SampleUpperCenterEvent
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
theorem center_event_bound_any {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {ν : Ω → FM} (hν : Measurable ν) (O : Set Ω) {R : ℝ} (hR : 0≤R) :
    (∫ x in Icc (-2:ℝ) 2, ∫ w in O, (((ν w).toMeasure univ)⁻¹).toReal * ((ν w).toMeasure (Metric.ball x R)).toReal ∂Q) ≤
      2*R*Q.real O := by
  let f := fun z : ℝ×Ω => (normalizedMeasure (ν z.2) (Metric.ball z.1 R)).toReal
  have mf : Measurable f := (joint_ball_meas hν R).ennreal_toReal
  have hle (z : ℝ×Ω) : f z ≤ 1 := by
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ _)).trans (normalized_total (ν z.2)))
  have if' : Integrable f ((volume.restrict (Icc (-2:ℝ) 2)).prod (Q.restrict O)) := by
    apply (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable
    exact ae_of_all _ fun z => by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hle z
  have h : (∫ x in Icc (-2:ℝ) 2, ∫ w in O, f (x,w) ∂Q) =
    ∫ w in O, ∫ x in Icc (-2:ℝ) 2, f (x,w) ∂volume ∂Q := integral_integral_swap if'
  have hEq (x : ℝ) (w : Ω) :
    f (x,w) = (((ν w).toMeasure univ)⁻¹).toReal * ((ν w).toMeasure (Metric.ball x R)).toReal := by
    unfold f normalizedMeasure
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]
  simp_rw [← hEq]
  rw [h]
  have h_int : Integrable (fun w => ∫ x in Icc (-2:ℝ) 2, f (x,w)) (Q.restrict O) :=
    if'.integral_prod_right
  have hb (w : Ω) : (∫ x in Icc (-2:ℝ) 2, f (x,w)) ≤ 2*R := by
    unfold f normalizedMeasure
    simp only [Measure.smul_apply,smul_eq_mul]
    exact normalized_center_bound (ν w) hR
  have hh := integral_mono h_int (integrable_const (2*R)) hb
  simpa [mul_comm] using hh

theorem actual_center_event_bound_any {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure Ω} [IsFiniteMeasure Q] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {X Y : Paths.Process Ω} (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (t : ℝ≥0) (O : Set Ω) {R : ℝ} (hR : 0≤R) :
    (∫ x in Icc (-2:ℝ) 2, ∫ w in O, (piMass X Y t (Metric.ball x R) w).toReal ∂Q) ≤
      2*R*Q.real O := by
  have h := center_event_bound_any (ν:=gapState X Y t) ((gap_adapted hx hy ho).measurable) O hR (Q:=Q)
  simpa only [piMass,ENNReal.toReal_mul] using h


theorem center_event_integrable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {ν : Ω → FM} (hν : Measurable ν) (O : Set Ω) (R : ℝ) :
    IntegrableOn (fun x => ∫ w in O, (normalizedMeasure (ν w) (Metric.ball x R)).toReal ∂Q)
      (Icc (-2:ℝ) 2) := by
  let f := fun z : ℝ×Ω => (normalizedMeasure (ν z.2) (Metric.ball z.1 R)).toReal
  have mf : Measurable f := (joint_ball_meas hν R).ennreal_toReal
  have hle (z : ℝ×Ω) : f z ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans (normalized_total (ν z.2)))
  have if' : Integrable f ((volume.restrict (Icc (-2:ℝ) 2)).prod (Q.restrict O)) := by
    apply (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable
    exact ae_of_all _ fun z => by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hle z
  exact if'.integral_prod_left

theorem actual_center_event_integrable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure Ω} [IsFiniteMeasure Q] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {X Y : Paths.Process Ω} (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (t : ℝ≥0) (O : Set Ω) (R : ℝ) :
    IntegrableOn (fun x => ∫ w in O, (piMass X Y t (Metric.ball x R) w).toReal ∂Q)
      (Icc (-2:ℝ) 2) := by
  have h := center_event_integrable (ν:=gapState X Y t) ((gap_adapted hx hy ho).measurable) O R (Q:=Q)
  simpa only [piMass,normalizedMeasure,Measure.smul_apply,smul_eq_mul] using h

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.actual_center_event_bound_any
#print axioms Unified.DotTakeover.SampleUpper.actual_center_event_integrable

