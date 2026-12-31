import Unified.DotTakeover.Halfline.HalflinePulseTransport
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline
theorem pulse_time_convolution (C A s t : ℝ) (hs : 0 ≤ s) :
    (∫ r in Ioo 0 t, Real.exp (-C*(t-r)) * (C*(if s < r then A else 0))) =
      if s < t then A - Real.exp (-C*(t-s))*A else 0 := by
  by_cases hst : s < t
  · rw [if_pos hst]
    rw [← exponential_pulse_integral C A s t hst, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hsr : s < r
    · by_cases hrt : r < t
      · have hr : 0 < r := hs.trans_lt hsr
        simp [indicator_of_mem,show r ∈ Ioo (0:ℝ) t from ⟨hr,hrt⟩,
          show r ∈ Ioo s t from ⟨hsr,hrt⟩,hsr]
      · simp [Set.indicator,hrt]
    · simp [Set.indicator,hsr]
  · rw [if_neg hst]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    have hsr : ¬ s < r := not_lt.mpr (hr.2.le.trans (le_of_not_gt hst))
    simp [hsr]

theorem full_damped_point (C s t x y a : ℝ) (hs : 0 ≤ s) :
    damp C (fun r z => C*(heatKernel (r-s) (z-y)*a)) t x =
    (if s < t then heatKernel (t-s) (x-y)*a - Real.exp (-C*(t-s))*(heatKernel (t-s) (x-y)*a) else 0) := by
  rw [← pulse_time_convolution C (heatKernel (t-s) (x-y)*a) s t hs]
  unfold damp smoothed
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have h := (full_point_transport s t r x y a hr.2).2
  congr 1
  simp_rw [mul_left_comm _ C]
  rw [integral_const_mul,h]

theorem killed_damped_point {H : Set ℝ} {d : ℝ} (side : H = Ioi d ∨ H = Iio d)
    (C s t x y a : ℝ) (hs : 0 ≤ s) :
    (∫ r in Ioo 0 t, Real.exp (-C*(t-r)) * readK H d t x (fun q => C*(killed H d (q.1-s) q.2 y*a)) r) =
    (if s < t then killed H d (t-s) x y*a - Real.exp (-C*(t-s))*(killed H d (t-s) x y*a) else 0) := by
  rw [← pulse_time_convolution C (killed H d (t-s) x y*a) s t hs]
  unfold readK
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have h := (killed_point_transport side s t r x y a hr.2).2
  congr 1
  simp_rw [mul_left_comm _ C]
  rw [integral_const_mul,h]

#print axioms pulse_time_convolution
#print axioms full_damped_point
#print axioms killed_damped_point
end SHEClosed.Actual.Takeover.Halfline
