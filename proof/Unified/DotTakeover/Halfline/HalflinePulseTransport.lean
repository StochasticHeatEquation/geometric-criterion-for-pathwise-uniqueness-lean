import Group15V2.Undamped
import Unified.DotTakeover.Halfline.HalflineRawBind
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline
theorem exponential_pulse_integral (C A s t : ℝ) (hst : s < t) :
    (∫ r in Ioo s t, Real.exp (-C*(t-r)) * (C*A)) =
      A - Real.exp (-C*(t-s))*A := by
  have hd (r : ℝ) : HasDerivAt (fun u ↦ Real.exp (-C*(t-u))*A)
      (Real.exp (-C*(t-r))*(C*A)) r := by
    convert (((((hasDerivAt_id' r).const_sub t).const_mul (-C)).exp).mul_const A) using 1
    ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hst.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem full_point_transport (s t r x y a : ℝ) (hr : r < t) :
    Integrable (fun z : ℝ => heatKernel (t-r) (x-z) * (heatKernel (r-s) (z-y)*a)) ∧
    (∫ z : ℝ, heatKernel (t-r) (x-z) * (heatKernel (r-s) (z-y)*a)) =
      if s < r then heatKernel (t-s) (x-y)*a else 0 := by
  by_cases hs : s < r
  · simp only [if_pos hs]
    simp_rw [← mul_assoc]
    exact ⟨(integrable_heatKernel_mul_heatKernel (sub_pos.mpr hr) (sub_pos.mpr hs) x y).mul_const a,
      by rw [integral_mul_const,integral_heatKernel_mul_heatKernel (sub_pos.mpr hr)
        (sub_pos.mpr hs),sub_add_sub_cancel]⟩
  · simp [heatKernel,mt sub_pos.mp hs,hs]

theorem killed_point_transport {H : Set ℝ} {d : ℝ} (side : H = Ioi d ∨ H = Iio d)
    (s t r x y a : ℝ) (hr : r < t) :
    Integrable (fun z : ℝ => killed H d (t-r) x z * (killed H d (r-s) z y*a)) ∧
    (∫ z : ℝ, killed H d (t-r) x z * (killed H d (r-s) z y*a)) =
      if s < r then killed H d (t-s) x y*a else 0 := by
  by_cases hs : s < r
  · simp only [if_pos hs]
    have h := semigroup side (sub_pos.mpr hr) (sub_pos.mpr hs) x y
    simp_rw [← mul_assoc]
    have hi : Integrable (fun z : ℝ => killed H d (t-r) x z * killed H d (r-s) z y) := by
      have hm : MeasurableSet H := (open_side side).measurableSet
      refine (integrable_heatKernel_mul_heatKernel (sub_pos.mpr hr) (sub_pos.mpr hs) x y).mono'
        (((km hm d (u:=fun _ : ℝ => t-r) (x:=fun _ => x) (y:=id) measurable_const measurable_const measurable_id).mul
          (km hm d (u:=fun _ : ℝ => r-s) (x:=id) (y:=fun _ => y) measurable_const measurable_id measurable_const)).aestronglyMeasurable) ?_
      filter_upwards with z
      obtain ⟨h₁,h₂⟩ := killed_bounds side (sub_pos.mpr hr) x z
      obtain ⟨h₃,h₄⟩ := killed_bounds side (sub_pos.mpr hs) z y
      rw [Real.norm_of_nonneg (mul_nonneg h₁ h₃)]
      exact mul_le_mul h₂ h₄ h₃ (heatKernel_nonneg _ _)
    exact ⟨hi.mul_const a,by rw [integral_mul_const,h,sub_add_sub_cancel]⟩
  · simp [killed,heatKernel,mt sub_pos.mp hs,hs]

#print axioms exponential_pulse_integral
#print axioms full_point_transport
#print axioms killed_point_transport
end SHEClosed.Actual.Takeover.Halfline
