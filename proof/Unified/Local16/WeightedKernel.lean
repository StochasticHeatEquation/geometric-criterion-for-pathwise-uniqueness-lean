import Unified.HeatStart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Short spatial control, v2 4fc7a0a2, proof lines 66–73.
Adapted from Actual 0fab9adc, Weighted/Kernel.lean. The terminal heat time D/2
is separate from the integration cutoff δ. -/
open MeasureTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local16.Weighted

def w (D : ℝ) (p : ℝ × ℝ) := heatKernel (D/2-p.1) p.2

def strip (v δ : ℝ) := (volume.restrict (Ioo v δ)).prod (volume : Measure ℝ)
instance (v δ : ℝ) : SFinite (strip v δ) := by unfold strip; infer_instance

theorem measurable_w (D : ℝ) : Measurable (w D) := by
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

def quotient (D v z : ℝ) (p : ℝ × ℝ) :=
  heatKernel (p.1-v) (p.2-z) * w D p / heatKernel (D/2-v) z

theorem measurable_quotient (D v z : ℝ) : Measurable (quotient D v z) := by
  have h : Measurable (fun p : ℝ × ℝ => heatKernel (p.1-v) (p.2-z)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_fst.sub_const v))
      ?_ measurable_const
    fun_prop
  exact (h.mul (measurable_w D)).div_const _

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

variable {D v t δ : ℝ}

theorem variance (hD : 4 ≤ D) (hv : 0 ≤ v) (ht : v < t) (hu : t < 1) :
    (t-v)/2 ≤ (D/2-t)*(t-v)/(D/2-v) ∧ (D/2-t)*(t-v)/(D/2-v) ≤ t-v := by
  have hp : 0 < D/2-v := by linarith
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (show 0 ≤ D/2-2*t+v by linarith)]
  · rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg (t-v)]

theorem normalized (hD : 4 ≤ D) (ht : v < t) (hu : t < 1) (y z : ℝ) :
    quotient D v z (t,y) =
      heatKernel ((D/2-t)*(t-v)/(D/2-v)) ((D/2-t)*z/(D/2-v)-y) := by
  have e := bridge (show 0 < D/2-t by linarith) (sub_pos.mpr ht) 0 y z
  rw [show D/2-t+(t-v) = D/2-v by ring] at e
  simpa only [quotient,w,zero_sub,heatKernel_neg,mul_zero,zero_add] using e

theorem quotient_slice (hD : 4 ≤ D) (hv : 0 ≤ v) (ht : v < t) (hu : t < 1) (z : ℝ) :
    (∫⁻ y, ENNReal.ofReal (quotient D v z (t,y)) ^ (2:ℝ)) ≤
      ENNReal.ofReal (factor 2 * 2) * ENNReal.ofReal ((t-v)^(-(1/2:ℝ))) := by
  have hr := sub_pos.mpr ht
  have hl : 0 < D/2-t := by linarith
  have hf : 0 ≤ factor 2 := by unfold factor; positivity
  have hden : 0 < D/2-v := by linarith
  simp_rw [fun y => normalized hD ht hu y z]
  rw [heat_slice (by norm_num) (by positivity), show (1-(2:ℝ))/2 = -(1/2) by norm_num,
    ← ENNReal.ofReal_mul (by positivity),mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hf
  rw [show D/2-v = D/2-t+(t-v) by ring, two_mul]
  exact (variance_bound hl hr).trans (add_le_add
    (Real.rpow_le_rpow_of_nonpos hr (by linarith) (by norm_num)) le_rfl)

theorem quotient_bound (hD : 4 ≤ D) (hv : 0 ≤ v) (hv' : v ≤ δ) (hu : δ < 1) (z : ℝ) :
    (∫⁻ p, ENNReal.ofReal (quotient D v z p) ^ (2:ℝ) ∂strip v δ) ≤
      ENNReal.ofReal (factor 2 * 4) := by
  rcases hv'.eq_or_lt with rfl|hlt
  · simp [strip]
  unfold strip
  rw [lintegral_prod _ (((measurable_quotient D v z).ennreal_ofReal.pow_const (2:ℝ)).aemeasurable)]
  trans ∫⁻ t in Ioo v δ, ENNReal.ofReal (factor 2 * 2) * ENNReal.ofReal ((t-v)^(-(1/2:ℝ)))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
      quotient_slice hD hv ht.1 (ht.2.trans hu) z
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,start_integral hlt,
      ← ENNReal.ofReal_mul (by unfold factor; positivity)]
    have hf : 0 ≤ factor 2 := by unfold factor; positivity
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hf
    linarith [Real.rpow_le_one (sub_nonneg.mpr hlt.le)
      (show δ-v ≤ 1 by linarith) (by norm_num : (0:ℝ) ≤ 1/2)]

def causal (D v z : ℝ) (p : ℝ × ℝ) := w D p * heatKernel (p.1-v) (p.2-z)

theorem causal_eq (hD : 4 ≤ D) (hv : v < 1) (z : ℝ) (p : ℝ × ℝ) :
    causal D v z p = heatKernel (D/2-v) z * quotient D v z p := by
  unfold causal quotient
  rw [mul_div_cancel₀ _ (heatKernel_pos (show 0 < D/2-v by linarith) z).ne',mul_comm]

theorem causal_sq (hD : 4 ≤ D) (hv : 0 ≤ v) (hv' : v ≤ δ) (hu : δ < 1) (z : ℝ) :
    (∫⁻ p, ENNReal.ofReal (causal D v z p) ^ (2:ℝ) ∂strip v δ) ≤
      ENNReal.ofReal (factor 2 * 4 * (w D (v,z))^2) := by
  simp_rw [causal_eq hD (hv'.trans_lt hu) z, ENNReal.ofReal_mul (heatKernel_nonneg _ _),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  rw [lintegral_const_mul _ ((measurable_quotient D v z).ennreal_ofReal.pow_const _),
    ENNReal.ofReal_mul (by unfold factor; positivity),
    show w D (v,z) = heatKernel (D/2-v) z from rfl,
    ENNReal.ofReal_pow (heatKernel_nonneg _ _), mul_comm]
  apply mul_le_mul'
  · exact quotient_bound hD hv hv' hu z
  · norm_num

end Unified.Local16.Weighted
