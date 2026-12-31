import Unified.DotTakeover.OccupationPi
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation

/-- The normalized actual gap is a subprobability, including the extinction
convention. No lower bound on the current gap mass is needed. -/
def normalizedMeasure (ν : FM) : Measure ℝ := (ν.toMeasure univ)⁻¹ • ν.toMeasure

theorem normalized_total (ν : FM) : normalizedMeasure ν univ ≤ 1 := by
  unfold normalizedMeasure
  rw [Measure.smul_apply,smul_eq_mul]
  by_cases h : ν.toMeasure univ=0
  · rw [h,mul_zero]; exact zero_le
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _) ]

instance (ν : FM) : IsFiniteMeasure (normalizedMeasure ν) :=
  ⟨(normalized_total ν).trans_lt ENNReal.one_lt_top⟩

theorem moving_ball_integral (p : Measure ℝ) [IsFiniteMeasure p] {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ x, p (Metric.ball x R)) = ENNReal.ofReal (2*R)*p univ := by
  let G := {z : ℝ×ℝ | dist z.1 z.2 < R}
  let f := G.indicator (fun _ => (1:ℝ≥0∞))
  have hG : MeasurableSet G := measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const
  have hf : Measurable f := measurable_const.indicator hG
  have h1 (x : ℝ) : (∫⁻ y, f (x,y) ∂p) = p (Metric.ball x R) := by
    have he : (fun y => f (x,y)) = (Metric.ball x R).indicator (fun _ => (1:ℝ≥0∞)) := by
      ext y
      by_cases h : y∈Metric.ball x R
      · rw [indicator_of_mem h,show f (x,y)=1 from indicator_of_mem (show (x,y)∈G from by simpa [G,Metric.mem_ball,dist_comm] using h) _]
      · rw [indicator_of_notMem h,show f (x,y)=0 from indicator_of_notMem (show (x,y)∉G from by simpa [G,Metric.mem_ball,dist_comm] using h) _]
    rw [he,lintegral_indicator measurableSet_ball,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have h2 (y : ℝ) : (∫⁻ x, f (x,y)) = ENNReal.ofReal (2*R) := by
    have he : (fun x => f (x,y)) = (Metric.ball y R).indicator (fun _ => (1:ℝ≥0∞)) := by
      ext x
      by_cases h : x∈Metric.ball y R
      · rw [indicator_of_mem h,show f (x,y)=1 from indicator_of_mem (show (x,y)∈G from h) _]
      · rw [indicator_of_notMem h,show f (x,y)=0 from indicator_of_notMem (show (x,y)∉G from h) _]
    rw [he,lintegral_indicator measurableSet_ball,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_ball]
  simp_rw [← h1]
  rw [lintegral_lintegral_swap (μ:=volume) (ν:=p) (f:=fun x y => f (x,y)) (show AEMeasurable (Function.uncurry (fun x y => f (x,y))) (volume.prod p) from hf.aemeasurable)]
  simp_rw [h2,lintegral_const]

theorem moving_ball_meas (p : Measure ℝ) [IsFiniteMeasure p] (R : ℝ) :
    Measurable (fun x => p (Metric.ball x R)) := by
  let G := {z : ℝ×ℝ | dist z.1 z.2 < R}
  let f := G.indicator (fun _ => (1:ℝ≥0∞))
  have hG : MeasurableSet G := measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const
  have hf : Measurable f := measurable_const.indicator hG
  have h1 (x : ℝ) : (∫⁻ y, f (x,y) ∂p) = p (Metric.ball x R) := by
    have he : (fun y => f (x,y)) = (Metric.ball x R).indicator (fun _ => (1:ℝ≥0∞)) := by
      ext y
      by_cases h : y∈Metric.ball x R
      · rw [indicator_of_mem h,show f (x,y)=1 from indicator_of_mem (show (x,y)∈G from by simpa [G,Metric.mem_ball,dist_comm] using h) _]
      · rw [indicator_of_notMem h,show f (x,y)=0 from indicator_of_notMem (show (x,y)∉G from by simpa [G,Metric.mem_ball,dist_comm] using h) _]
    rw [he,lintegral_indicator measurableSet_ball,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  simp_rw [← h1]
  exact hf.lintegral_prod_right'

theorem normalized_center_bound (ν : FM) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Icc (-2:ℝ) 2, ((ν.toMeasure univ)⁻¹*ν.toMeasure (Metric.ball x R)).toReal) ≤ 2*R := by
  let p := normalizedMeasure ν
  have mP := moving_ball_meas p R
  have hEq : ∀ x, p (Metric.ball x R) = (ν.toMeasure univ)⁻¹*ν.toMeasure (Metric.ball x R) := by
    intro x
    rw [show p=normalizedMeasure ν from rfl,normalizedMeasure,Measure.smul_apply,smul_eq_mul]
  simp_rw [← hEq]
  rw [integral_toReal mP.aemeasurable (ae_of_all _ fun x => measure_lt_top p _)]
  have h := lintegral_mono' (μ:=volume.restrict (Icc (-2:ℝ) 2)) (ν:=volume) Measure.restrict_le_self (f:=fun x => p (Metric.ball x R)) le_rfl
  rw [moving_ball_integral p hR] at h
  have h' := h.trans (by
    calc ENNReal.ofReal (2*R)*p univ ≤ ENNReal.ofReal (2*R)*1 := by gcongr; exact normalized_total ν
         _ = _ := mul_one _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h').trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem actual_center_bound {Ω : Type*} (X Y : Paths.Process Ω) (t : ℝ≥0) (w : Ω) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Icc (-2:ℝ) 2, (piMass X Y t (Metric.ball x R) w).toReal) ≤ 2*R :=
  normalized_center_bound (gapState X Y t w) hR

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.actual_center_bound

