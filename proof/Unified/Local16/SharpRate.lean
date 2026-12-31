import Unified.Local16.LossMix
import Unified.Local16.FractionMix

/-! Identify the fractional damping as the integral of the concavity
loss and compare it with the first two logarithmic characteristics. -/
open MeasureTheory Set Filter Real Unified.Stable Unified.Stable.Laplace
open scoped ENNReal
noncomputable section
namespace Unified.Local16

variable (a : Index) {q : ℝ}

theorem loss_integrable (hq : 0 < q) (hq' : q < 1) :
    Integrable (fracLoss q) (marks a) := by
  have hm : Measurable (fracLoss q) := by unfold fracLoss; fun_prop
  refine ((logDrift_integrable a).const_mul (1-q)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [marks_pos a] with z hz
  rw [Real.norm_of_nonneg (fracLoss_nonneg hq hq' hz)]
  exact sub_nonneg.mp (by rw [loss_identity hz q]; exact mul_nonneg (by positivity) (psi_nonneg _))

theorem loss_integral (hq : 0 < q) (hq' : q < 1) :
    (∫ z, fracLoss q z ∂marks a) = fracRate a q := by
  have hN := fracNorm_pos hq hq'
  have hfg := sub_pos.mpr (hq'.trans a.property.1)
  have hn : 0 ≤ᵐ[marks a] fracLoss q :=
    (marks_pos a).mono (fun z hz => fracLoss_nonneg hq hq' hz)
  have hm : Measurable (Function.uncurry (lossKernel q)) := by
    unfold Function.uncurry lossKernel fracWt psi
    fun_prop
  have he : ENNReal.ofReal (fracNorm q) *
      ENNReal.ofReal (∫ z, fracLoss q z ∂marks a) = fracPrice a q 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (loss_integrable a hq hq') hn,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_congr_ae ((marks_pos a).mono fun _ h => loss_mix hq hq' h),
      lintegral_lintegral_swap hm.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
    have hp : 0 < c := hc
    obtain ⟨hi,hi'⟩ := laplace_compensator a hp.le
    have h₁ : Integrable (fun z => psi (c*z)) (marks a) := hi
    have h₂ : (∫ z, psi (c*z) ∂marks a) = c^a.val := hi'
    unfold lossKernel
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
      (show fracWt q c ≠ ∞ from ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top),
      ← ofReal_integral_eq_lintegral_ofReal h₁ (ae_of_all _ fun _ => psi_nonneg _),
      h₂,mul_assoc]
    simpa only [ENNReal.toReal_one,mul_one,ENNReal.ofReal_one] using frac_scale a q hp 1 1
  rw [fracPrice,gamma_mix hfg zero_lt_one,Real.one_rpow,mul_one,
    ← ENNReal.ofReal_mul hN.le] at he
  have h := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg hN.le (integral_nonneg_of_ae hn)) (Gamma_pos_of_pos hfg).le).mp he
  exact (eq_div_iff hN.ne').mpr ((mul_comm _ _).trans h)

theorem sharp_rate (hq : 0 < q) (hq' : q < 1) :
    (1-q)*c₁ a - (1-q)^2/2*c₂ a ≤ fracRate a q := by
  rw [← loss_integral a hq hq',c₁,c₂,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((logDrift_integrable a).const_mul _) ((logSquare_integrable a).const_mul _)]
  apply integral_mono_ae (((logDrift_integrable a).const_mul _).sub
    ((logSquare_integrable a).const_mul _)) (loss_integrable a hq hq')
  filter_upwards [marks_pos a] with z hz
  have hh := psi_half_upper (mul_nonneg (sub_pos.mpr hq').le
    (log_nonneg (show 1 ≤ 1+z by linarith)))
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+z by positivity)
  rw [← loss_identity hz q] at h
  simp only [Pi.sub_apply,logSquare]
  linarith

end Unified.Local16
