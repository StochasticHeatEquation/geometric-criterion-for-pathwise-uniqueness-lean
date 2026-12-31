import Unified.HeatStart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Short

/-! g16 f3a495ef3 WeightedKernel with free pole, shifted interval and square-root duration. -/
def w (D x : ℝ) (p : ℝ × ℝ) := heatKernel (D-p.1) (x-p.2)

def strip (v δ : ℝ) := (volume.restrict (Ioo v δ)).prod (volume : Measure ℝ)
instance stripSFinite (v δ : ℝ) : SFinite (strip v δ) := by unfold strip; infer_instance

theorem measurable_w (D x : ℝ) : Measurable (w D x) := by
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

def quotient (D x v z : ℝ) (p : ℝ × ℝ) :=
  heatKernel (p.1-v) (p.2-z) * w D x p / heatKernel (D-v) (x-z)

theorem measurable_quotient (D x v z : ℝ) : Measurable (quotient D x v z) := by
  have h : Measurable (fun p : ℝ × ℝ => heatKernel (p.1-v) (p.2-z)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_fst.sub_const v))
      ?_ measurable_const
    fun_prop
  exact (h.mul (measurable_w D x)).div_const _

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

variable {D v t δ b : ℝ} (x : ℝ)

theorem normalized (hD : 1 ≤ D-δ) (ht : v < t) (hu : t < δ) (y z : ℝ) :
    quotient D x v z (t,y) =
      heatKernel ((D-t)*(t-v)/(D-v)) (((t-v)*x+(D-t)*z)/(D-v)-y) := by
  have e := bridge (show 0 < D-t by linarith) (sub_pos.mpr ht) x y z
  rw [show D-t+(t-v) = D-v by ring] at e
  simpa only [quotient,w] using e

theorem quotient_slice (hD : 1 ≤ D-δ) (hv : t-v ≤ 1) (ht : v < t) (hu : t < δ) (z : ℝ) :
    (∫⁻ y, ENNReal.ofReal (quotient D x v z (t,y)) ^ (2:ℝ)) ≤
      ENNReal.ofReal (factor 2 * 2) * ENNReal.ofReal ((t-v)^(-(1/2:ℝ))) := by
  have hr := sub_pos.mpr ht
  have hl : 0 < D-t := by linarith
  have hf : 0 ≤ factor 2 := by unfold factor; positivity
  have hden : 0 < D-v := by linarith
  simp_rw [fun y => normalized x hD ht hu y z]
  rw [heat_slice (by norm_num) (by positivity), show (1-(2:ℝ))/2 = -(1/2) by norm_num,
    ← ENNReal.ofReal_mul (by positivity),mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hf
  rw [show D-v = D-t+(t-v) by ring, two_mul]
  exact (variance_bound hl hr).trans (add_le_add
    (Real.rpow_le_rpow_of_nonpos hr (by linarith) (by norm_num)) le_rfl)

theorem quotient_bound (hD : 1 ≤ D-δ) (hv : b ≤ v) (hv' : v ≤ δ) (hu : δ-b ≤ 1) (z : ℝ) :
    (∫⁻ p, ENNReal.ofReal (quotient D x v z p) ^ (2:ℝ) ∂strip v δ) ≤
      ENNReal.ofReal (factor 2 * 4 * (δ-b)^(1/2:ℝ)) := by
  rcases hv'.eq_or_lt with rfl|hlt
  · simp [strip]
  unfold strip
  rw [lintegral_prod _ (((measurable_quotient D x v z).ennreal_ofReal.pow_const (2:ℝ)).aemeasurable)]
  trans ∫⁻ t in Ioo v δ, ENNReal.ofReal (factor 2 * 2) * ENNReal.ofReal ((t-v)^(-(1/2:ℝ)))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
      quotient_slice x hD (by linarith [ht.2]) ht.1 ht.2 z
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,start_integral hlt,
      ← ENNReal.ofReal_mul (by unfold factor; positivity)]
    have hf : 0 ≤ factor 2 := by unfold factor; positivity
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hf
    linarith [Real.rpow_le_rpow (sub_nonneg.mpr hlt.le)
      (show δ-v ≤ δ-b by linarith) (by norm_num : (0:ℝ) ≤ 1/2)]

def causal (D x v z : ℝ) (p : ℝ × ℝ) := w D x p * heatKernel (p.1-v) (p.2-z)

theorem causal_eq (hD : 1 ≤ D-δ) (hv : v ≤ δ) (z : ℝ) (p : ℝ × ℝ) :
    causal D x v z p = heatKernel (D-v) (x-z) * quotient D x v z p := by
  unfold causal quotient
  rw [mul_div_cancel₀ _ (heatKernel_pos (show 0 < D-v by linarith) (x-z)).ne',mul_comm]

theorem causal_sq (hD : 1 ≤ D-δ) (hv : b ≤ v) (hv' : v ≤ δ) (hu : δ-b ≤ 1) (z : ℝ) :
    (∫⁻ p, ENNReal.ofReal (causal D x v z p) ^ (2:ℝ) ∂strip v δ) ≤
      ENNReal.ofReal (factor 2 * 4 * (δ-b)^(1/2:ℝ) * (w D x (v,z))^2) := by
  have hlen := sub_nonneg.mpr (hv.trans hv')
  simp_rw [causal_eq x hD hv' z, ENNReal.ofReal_mul (heatKernel_nonneg _ _),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  rw [lintegral_const_mul _ ((measurable_quotient D x v z).ennreal_ofReal.pow_const _),
    ENNReal.ofReal_mul (by unfold factor; positivity),
    show w D x (v,z) = heatKernel (D-v) (x-z) from rfl,
    ENNReal.ofReal_pow (heatKernel_nonneg _ _), mul_comm]
  apply mul_le_mul'
  · exact quotient_bound x hD hv hv' hu z
  · norm_num

end Unified.Local17.Short

#check Unified.Local17.Short.w
#print axioms Unified.Local17.Short.w
#check Unified.Local17.Short.strip
#print axioms Unified.Local17.Short.strip
#check Unified.Local17.Short.stripSFinite
#print axioms Unified.Local17.Short.stripSFinite
#check Unified.Local17.Short.measurable_w
#print axioms Unified.Local17.Short.measurable_w
#check Unified.Local17.Short.factor
#print axioms Unified.Local17.Short.factor
#check Unified.Local17.Short.heat_power
#print axioms Unified.Local17.Short.heat_power
#check Unified.Local17.Short.heat_slice
#print axioms Unified.Local17.Short.heat_slice
#check Unified.Local17.Short.quotient
#print axioms Unified.Local17.Short.quotient
#check Unified.Local17.Short.measurable_quotient
#print axioms Unified.Local17.Short.measurable_quotient
#check Unified.Local17.Short.bridge
#print axioms Unified.Local17.Short.bridge
#check Unified.Local17.Short.start_integral
#print axioms Unified.Local17.Short.start_integral
#check Unified.Local17.Short.variance_bound
#print axioms Unified.Local17.Short.variance_bound
#check Unified.Local17.Short.normalized
#print axioms Unified.Local17.Short.normalized
#check Unified.Local17.Short.quotient_slice
#print axioms Unified.Local17.Short.quotient_slice
#check Unified.Local17.Short.quotient_bound
#print axioms Unified.Local17.Short.quotient_bound
#check Unified.Local17.Short.causal
#print axioms Unified.Local17.Short.causal
#check Unified.Local17.Short.causal_eq
#print axioms Unified.Local17.Short.causal_eq
#check Unified.Local17.Short.causal_sq
#print axioms Unified.Local17.Short.causal_sq
