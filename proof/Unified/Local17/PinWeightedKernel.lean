/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Weighted/Kernel.lean. -/
import Unified.Local17.PinJointWindow
open MeasureTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Weighted

def w (x : ℝ) (p : ℝ × ℝ) := heatKernel (1-p.1) (x-p.2)

def unitBox := (volume.restrict (Ioo (0:ℝ) 1)).prod (volume : Measure ℝ)
instance : SFinite unitBox := by unfold unitBox; infer_instance

theorem measurable_w (x : ℝ) : Measurable (w x) := by
  unfold w heatKernel
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_fst))
    ?_ measurable_const
  fun_prop

def factor (p : ℝ) := (Real.sqrt (2*Real.pi))⁻¹ ^ p * Real.sqrt (2*Real.pi / p)

theorem heat_power {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (z : ℝ) :
    heatKernel r z ^ p = factor p * r^((1-p)/2) * heatKernel (r/p) z := by
  have h : 0 < r/p := by positivity
  rw [heatKernel,ite_eq_left hr,heatKernel,ite_eq_left h,Real.mul_rpow (by positivity) (by positivity),
      ← Real.exp_mul,show -(z^2)/(2*r)*p = -(z^2)/(2*(r/p)) by field_simp,
      show 2*Real.pi*(r/p) = (2*Real.pi/p)*r by ring,
      Real.sqrt_mul (show 0 ≤ 2*Real.pi by positivity) r,Real.sqrt_mul (show 0 ≤ 2*Real.pi/p by positivity) r,mul_inv,
      Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow (Real.sqrt_nonneg r),
      show (1-p)/2 = 1/2 - 1/2*p by ring,Real.rpow_sub hr,Real.rpow_mul hr.le,
      ← Real.sqrt_eq_rpow]
  unfold factor
  have hs := Real.sqrt_pos.mpr (show 0 < 2*Real.pi/p by positivity)
  have hr' := Real.sqrt_pos.mpr hr
  field_simp

theorem heat_slice {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (heatKernel r (x-y)) ^ p) =
      ENNReal.ofReal (factor p * r^((1-p)/2)) := by
  simp_rw [fun y => ENNReal.ofReal_rpow_of_nonneg (heatKernel_nonneg r (x-y)) hp.le,
    heat_power hp hr]
  have h : 0 < r/p := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_heatKernel_sub h x).const_mul _)
    (ae_of_all _ fun y => mul_nonneg (by unfold factor; positivity) (heatKernel_nonneg _ _)),
    integral_const_mul,integral_heatKernel_sub h,mul_one]

theorem lag_integral {p T v : ℝ} (hp : -1 < p) (hv : v < T) :
    (∫⁻ s in Ioo v T, ENNReal.ofReal ((T-s)^p)) =
      ENNReal.ofReal ((T-v)^(p+1)/(p+1)) := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a:=T-v) (b:=T-T) hp).comp_sub_left T
  rw [sub_sub_cancel,sub_sub_cancel] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv.le).mp hi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using
      Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
    setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hv.le,
    intervalIntegral.integral_comp_sub_left (fun x => x^p),sub_self,integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith : p+1 ≠ 0),sub_zero]

def bracket (p : ℝ) := factor p * (1 / ((1-p)/2+1))

theorem weight_integral {p : ℝ} (hp : 0 < p) (hp' : p ≤ 2) (x : ℝ) :
    (∫⁻ z, ENNReal.ofReal (w x z)^p ∂unitBox) = ENNReal.ofReal (bracket p) := by
  have hf : 0 ≤ factor p := by unfold factor; positivity
  unfold unitBox
  rw [lintegral_prod _ (((measurable_w x).ennreal_ofReal.pow_const p).aemeasurable)]
  trans ∫⁻ s in Ioo (0:ℝ) 1, ENNReal.ofReal (factor p) * ENNReal.ofReal ((1-s)^((1-p)/2))
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [← ENNReal.ofReal_mul hf]
    exact heat_slice hp (sub_pos.mpr hs.2) x
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lag_integral (by linarith : -1 < (1-p)/2) zero_lt_one,sub_zero,Real.one_rpow,
      ← ENNReal.ofReal_mul hf]
    rfl

def quotient (x v z : ℝ) (p : ℝ × ℝ) :=
  heatKernel (p.1-v) (p.2-z) * w x p / heatKernel (1-v) (x-z)

theorem measurable_quotient (x v z : ℝ) : Measurable (quotient x v z) := by
  have h : Measurable (fun p : ℝ × ℝ => heatKernel (p.1-v) (p.2-z)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_fst.sub_const v))
      ?_ measurable_const
    fun_prop
  exact (h.mul (measurable_w x)).div_const _

theorem bridge {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y z : ℝ) :
    heatKernel t (y-z) * heatKernel s (x-y) / heatKernel (s+t) (x-z) =
      heatKernel (s*t/(s+t)) ((t*x+s*z)/(s+t)-y) := by
  have hp := heatKernel_pos (add_pos hs ht) (x-z)
  apply (div_eq_iff hp.ne').mpr
  have hv : 0 < s*t/(s+t) := by positivity
  have hnorm : Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * Real.pi * s) =
      Real.sqrt (2 * Real.pi * (s*t/(s+t))) * Real.sqrt (2 * Real.pi * (s+t)) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have he : -(y-z)^2/(2*t) + -(x-y)^2/(2*s) =
      -((t*x+s*z)/(s+t)-y)^2/(2*(s*t/(s+t))) + -(x-z)^2/(2*(s+t)) := by
    field_simp
    ring
  simp only [heatKernel,ite_eq_left hs,ite_eq_left ht,ite_eq_left hv,ite_eq_left (add_pos hs ht)]
  rw [mul_mul_mul_comm,← mul_inv,← Real.exp_add,hnorm,he,Real.exp_add,mul_inv]
  ring

theorem start_integral {v T : ℝ} (hv : v < T) :
    (∫⁻ s in Ioo v T, ENNReal.ofReal ((s-v)^(-(1/2:ℝ)))) =
      ENNReal.ofReal ((T-v)^(1/2:ℝ)/(1/2:ℝ)) := by
  have hp : -1 < -(1/2:ℝ) := by norm_num
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a:=v-v) (b:=T-v) hp).comp_sub_right v
  simp only [sub_add_cancel] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv.le).mp hi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using
      Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _),
    setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hv.le,
    intervalIntegral.integral_comp_sub_right (fun x => x^(-(1/2:ℝ))),sub_self,integral_rpow (Or.inl hp),
    show -(1/2:ℝ)+1 = 1/2 by norm_num,Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),sub_zero]

theorem variance_bound {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (s*t/(s+t))^(-(1/2:ℝ)) ≤ s^(-(1/2:ℝ)) + t^(-(1/2:ℝ)) := by
  rw [Real.rpow_neg (by positivity),Real.rpow_neg hs.le,Real.rpow_neg ht.le,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    ← Real.sqrt_inv,← Real.sqrt_inv,← Real.sqrt_inv,
    show (s*t/(s+t))⁻¹ = s⁻¹+t⁻¹ by field_simp; ring]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt (inv_pos.mpr hs).le,Real.sq_sqrt (inv_pos.mpr ht).le, mul_nonneg (Real.sqrt_nonneg s⁻¹) (Real.sqrt_nonneg t⁻¹)]⟩

theorem quotient_bound {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (x z : ℝ) :
    (∫⁻ p, ENNReal.ofReal (quotient x v z p) ^ (2:ℝ) ∂unitBox) ≤
      ENNReal.ofReal (factor 2 * (4 * (1-v)^(1/2:ℝ))) := by
  have hf : 0 ≤ factor 2 := by unfold factor; positivity
  unfold unitBox
  rw [lintegral_prod _ (((measurable_quotient x v z).ennreal_ofReal.pow_const (2:ℝ)).aemeasurable)]
  let a (s : ℝ) := ENNReal.ofReal ((1-s)^(-(1/2:ℝ)))
  let b (s : ℝ) := ENNReal.ofReal ((s-v)^(-(1/2:ℝ)))
  let G := fun s => ENNReal.ofReal (factor 2) * (a s + b s)
  trans ∫⁻ s in Ioo v 1, G s
  · have ht : Ioo v 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left hv
    rw [← show (Ioo v 1 ∩ Ioo 0 1) = Ioo v 1 from inter_eq_self_of_subset_left ht,
      ← Measure.restrict_restrict measurableSet_Ioo, ← lintegral_indicator (f:=G) measurableSet_Ioo]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases h : v < s
    · rw [indicator_of_mem (show s ∈ Ioo v 1 from ⟨h,hs.2⟩)]
      have hl := sub_pos.mpr hs.2
      have hr := sub_pos.mpr h
      have he (y) : quotient x v z (s,y) =
          heatKernel ((1-s)*(s-v)/(1-s+(s-v))) (((s-v)*x+(1-s)*z)/(1-s+(s-v))-y) := by
        unfold quotient w
        simp only
        rw [show 1-v = 1-s+(s-v) by ring]
        exact bridge hl hr _ _ _
      simp_rw [he]
      rw [heat_slice (by norm_num) (by positivity),show (1-(2:ℝ))/2 = -(1/2) by norm_num,
        ENNReal.ofReal_mul hf]
      apply mul_le_mul_right
      unfold a b
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (variance_bound hl hr)
    · have hz (y) : quotient x v z (s,y) = 0 := by
        simp [quotient, heatKernel,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt h))]
      simp [hz]
  · unfold G a b
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (by fun_prop),lag_integral (by norm_num) hv',start_integral hv',
      show -(1/2:ℝ)+1 = 1/2 by norm_num,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hf,show (1-v)^(1/2:ℝ)/(1/2:ℝ)+(1-v)^(1/2:ℝ)/(1/2:ℝ) =
        4*(1-v)^(1/2:ℝ) by ring]
end G17Closed.Weighted
