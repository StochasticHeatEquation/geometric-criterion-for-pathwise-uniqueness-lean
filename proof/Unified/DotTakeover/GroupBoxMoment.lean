import Unified.DotTakeover.GroupBoxProfile
import Unified.DotTakeover.GroupBoxKernel

open MeasureTheory Set SheTheorem Unified Unified.Mild Unified.Translation SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxClock

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {a γ j k C t s L H x z R : ℝ}

theorem predict_nonneg (L k γ y : ℝ) (ht : 0 < t) (hc : 0 ≤ C) :
    0 ≤ predictC L t k γ C y :=
  mul_nonneg ballFactor_pos.le (by unfold momentConstant wide; positivity)

theorem predict_wide (L k γ y : ℝ) (ht : 0 < t) (hc : 0 ≤ C)
    (hj : 1 ≤ j) (hj' : j ≤ 2) :
    (2 * predictC L t k γ C y)^j ≤ (2 * predictC L t k γ C 0)^j * exp (y^2/64) := by
  have hb := predict_nonneg L k γ 0 ht hc
  have hy := predict_nonneg L k γ y ht hc
  have he : 1 ≤ exp (y^2/128) := Real.one_le_exp (by positivity)
  have hD : 1 + wide L y ≤ (1 + wide L 0) * exp (y^2/128) := by
    simp only [wide,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_div,exp_zero,mul_one,add_mul,one_mul]
    exact add_le_add he le_rfl
  have h : 2 * predictC L t k γ C y ≤ 2 * predictC L t k γ C 0 * exp (y^2/128) := by
    unfold predictC momentConstant
    rw [mul_assoc,mul_assoc ballFactor,mul_assoc (1 + C * _)]
    have hh := ballFactor_pos
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hD (by positivity)) hh.le) (by norm_num)
  refine (Real.rpow_le_rpow (by positivity) h (zero_le_one.trans hj)).trans ?_
  rw [Real.mul_rpow (by positivity) (exp_pos _).le,← Real.exp_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hj')])) (by positivity)

def cost (L t k γ C j : ℝ) := (2 * predictC L t k γ C 0)^j

theorem cost_nonneg (L k γ j : ℝ) (ht : 0 < t) (hc : 0 ≤ C) :
    0 ≤ cost L t k γ C j :=
  Real.rpow_nonneg (mul_nonneg (by norm_num) (predict_nonneg L k γ 0 ht hc)) _

theorem density_power (path : Paths.WeakData P F a μ X u) (hL : mass μ ≤ L)
    (ht : 0 < t) (ht₁ : t ≤ 1)
    (smoothing : ∀ T, ∃ J, Operator P X T J ∧ SmoothedBound P μ J T k γ j C)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hj : 1 ≤ j) (hj' : j ≤ 2) :
    ∀ᵐ p ∂boxMeasure t, (∫⁻ w, (u p.1.toNNReal w p.2 : ℝ≥0∞)^j ∂P) ≤
      ENNReal.ofReal (cost L t k γ C j * weight (j/2) p.1) * ENNReal.ofReal (exp (p.2^2/64)) := by
  have hs : ∀ᵐ p ∂boxMeasure t, 0 < p.1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono fun _ h => h.1
  filter_upwards [hs,predictable_norm path hL ht₁ smoothing hk hg hg' hc hj] with p hp h
  refine (stable_power hp (zero_lt_one.trans_le hj) (predict_nonneg L k γ p.2 ht hc) h).trans ?_
  have hw : 0 ≤ weight (j/2) p.1 := add_nonneg zero_le_one (Real.rpow_nonneg hp.le _)
  rw [← ENNReal.ofReal_mul (mul_nonneg (cost_nonneg L k γ j ht hc) hw)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_right_comm (cost _ _ _ _ _ _)]
  unfold weight
  rw [neg_div]
  exact mul_le_mul_of_nonneg_right (predict_wide L k γ p.2 ht hc hj hj') hw

def kernelCost (R a : ℝ) := wideCost R * Spatial.C a

theorem kernelCost_pos (R a : ℝ) : 0 < kernelCost R a :=
  mul_pos (wideCost_pos R) (Spatial.C_pos a)

theorem time_wide {D b : ℝ} (hD : 0 ≤ D) (ht : 0 < t) (ht' : t ≤ 1)
    (ha : 1 < a) (hb : b < 1) (hH : 0 < H) (hH' : H < min 1 ((3-a)/a))
    (hx : |x| ≤ R) (hz : |z| ≤ R) :
    (∫⁻ p, kernelPower a t x z p *
        (ENNReal.ofReal (D * weight b p.1) * ENNReal.ofReal (exp (p.2^2/64))) ∂boxMeasure t) ≤
      ENNReal.ofReal (D * |timeConstant t a b H (kernelCost R a)| * |x-z| ^ (H*a)) := by
  have ha₀ := zero_lt_one.trans ha
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hH'
  have hq : (a-1+H*a)/2 < 1 := by linarith [(lt_div_iff₀ ha₀).mp h2]
  let U := fun s => D * (kernelCost R a * (weight b s * (t-s) ^ (-((a-1+H*a)/2)))) *
    |x-z| ^ (H*a)
  have hi : IntegrableOn U (Ioo 0 t) :=
    (((weight_integrable ht hb hq).const_mul (kernelCost R a)).const_mul D).mul_const _
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] U := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hw : 0 ≤ weight b s := add_nonneg zero_le_one (Real.rpow_nonneg hs.1.le _)
    have hr := sub_pos.mpr hs.2
    have hK := kernelCost_pos R a
    change 0 ≤ U s
    unfold U
    positivity
  have he : (∫ s in Ioo 0 t, U s) ≤ D * |timeConstant t a b H (kernelCost R a)| * |x-z| ^ (H*a) := by
    unfold U timeConstant
    rw [integral_mul_const,integral_const_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hD) (by positivity)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal he)
  have hm : Measurable (weight b) := by unfold weight; fun_prop
  have hk : Measurable (fun p => kernelPower a t x z p *
      (ENNReal.ofReal (D * weight b p.1) * ENNReal.ofReal (exp (p.2^2/64)))) :=
    (measurable_kernelPower a t x z).mul
      ((measurable_const.mul (hm.comp measurable_fst)).ennreal_ofReal.mul (by fun_prop))
  unfold boxMeasure
  rw [lintegral_prod _ hk.aemeasurable,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hw : 0 ≤ weight b s := add_nonneg zero_le_one (Real.rpow_nonneg hs.1.le _)
  have hr := sub_pos.mpr hs.2
  have hr' : t-s ≤ 1 := by linarith [hs.1]
  have hK := kernelCost_pos R a
  simp only [kernelPower]
  simp_rw [mul_left_comm _ (ENNReal.ofReal (D * weight b s))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (spatial_wide ha.le hr hr' hx hz) _).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hD hw)]
  apply ENNReal.ofReal_le_ofReal
  change D * weight b s * (kernelCost R a * _ * _) ≤ U s
  rw [mul_assoc (kernelCost R a)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (interpolate_scale ha₀ hH h1.le (abs_nonneg (x-z)) hr) hK.le)
    (mul_nonneg hD hw)).trans_eq ?_
  unfold U
  ring

end SHEClosed.Actual.BoxClock
#print axioms SHEClosed.Actual.BoxClock.density_power
#print axioms SHEClosed.Actual.BoxClock.time_wide
