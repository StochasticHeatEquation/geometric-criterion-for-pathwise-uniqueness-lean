import Unified.Local16.WeightedInitial

/-! Adapted from Actual 0fab9adc Weighted/Holder.lean. Here D/2 is
strictly beyond the strip. The weight power is uniformly integrable. -/
open MeasureTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local16.Weighted

variable {D δ a j : ℝ}

theorem weight_integral (hD : 4 ≤ D) (_hδ : 0 ≤ δ) (hu : δ < 1) {r : ℝ} (hr : 0 < r) :
    (∫⁻ p, ENNReal.ofReal (w D p) ^ r ∂strip 0 δ) ≤ ENNReal.ofReal (factor r * (D/2)) := by
  unfold strip
  rw [lintegral_prod _ (((measurable_w D).ennreal_ofReal.pow_const r).aemeasurable)]
  trans ∫⁻ _ in Ioo (0:ℝ) δ, ENNReal.ofReal (factor r * (D/2))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : 1 ≤ D/2-t := by linarith [ht.2]
    have he := heat_slice hr (show 0 < D/2-t by linarith) 0
    simp only [zero_sub,heatKernel_neg] at he
    simp only [w,he]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_self_of_one_le ht' (by linarith)).trans
      (sub_le_self _ ht.1.le)) (by unfold factor; positivity)
  · rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      Real.volume_Ioo,sub_zero]
    exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr hu.le)

def exponent (a j : ℝ) := (a-j) * (2/(2-j))

def holderC (D a j : ℝ) :=
  ENNReal.ofReal (factor (exponent a j) * (D/2)) ^ (1/(2/(2-j)) : ℝ)

theorem holderC_finite (hj : j < 2) (D a : ℝ) : holderC D a j ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by have := sub_pos.mpr hj; positivity) ENNReal.ofReal_ne_top

theorem clock_holder (hD : 4 ≤ D) (hδ : 0 ≤ δ) (hu : δ < 1) (ha : a ≤ 2)
    (hj : 0 < j) (hja : j < a) {U : ℝ × ℝ → ℝ≥0∞} (hm : Measurable U) :
    (∫⁻ p, U p^j * ENNReal.ofReal (w D p)^(a-j) ∂strip 0 δ) ≤
      l2 δ U ^ j * holderC D a j := by
  have hj2 := hja.trans_le ha
  have hp : 0 < 2-j := sub_pos.mpr hj2
  have hq := sub_pos.mpr hja
  have hpair : Real.HolderConjugate (2/j) (2/(2-j)) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hj).mpr hj2,by field_simp; ring⟩
  let B := fun p => ENNReal.ofReal (w D p)^(a-j)
  have hb : Measurable B := (measurable_w D).ennreal_ofReal.pow_const _
  have he : 0 < exponent a j := by unfold exponent; positivity
  apply (ENNReal.lintegral_mul_le_Lp_mul_Lq (strip 0 δ) hpair
    (hm.pow_const j).aemeasurable hb.aemeasurable).trans
  unfold B l2 holderC
  simp_rw [← ENNReal.rpow_mul,show j*(2/j) = 2 by field_simp,
    show 1/(2/j) = 1/2*j by field_simp,show (a-j)*(2/(2-j)) = exponent a j from rfl]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (weight_integral hD hδ hu he)
    (by positivity)) _

end Unified.Local16.Weighted
