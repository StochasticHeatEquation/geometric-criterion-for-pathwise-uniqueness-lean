import Unified.Local16.WeightedHolder

/-! Retain the strip length in the weighted Hölder factor. -/
open MeasureTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local16.Weighted

variable {D δ a j : ℝ}

theorem weight_short (hD : 4 ≤ D) (_hδ : 0 ≤ δ) (hu : δ < 1) {r : ℝ} (hr : 0 < r) :
    (∫⁻ p, ENNReal.ofReal (w D p) ^ r ∂strip 0 δ) ≤ ENNReal.ofReal (factor r * (D/2)) * ENNReal.ofReal δ := by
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



theorem third_weight (hD : 16 ≤ D) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    heatKernel (D/3) x ≤ 2 * w D (t,x) := by
  have hp : 0 < D/3 := by linarith
  have hr : 0 < D/2-t := by linarith
  simp only [w,heatKernel,ite_eq_left hp,ite_eq_left hr,← mul_assoc]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),
      mul_comm _ (2:ℝ)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (Real.pi_pos.le) (show 0 ≤ 4*(D/3)-(D/2-t) by linarith)]
  · apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

theorem holder_short (hD : 4 ≤ D) (hδ : 0 ≤ δ) (hu : δ < 1) (ha : a ≤ 2)
    (hj : 0 < j) (hja : j < a) {U : ℝ × ℝ → ℝ≥0∞} (hm : Measurable U) :
    (∫⁻ p, U p^j * ENNReal.ofReal (w D p)^(a-j) ∂strip 0 δ) ≤
      l2 δ U ^ j * (holderC D a j * ENNReal.ofReal δ ^ (1-j/2)) := by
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
  apply mul_le_mul_right
  apply (ENNReal.rpow_le_rpow (weight_short hD hδ hu he) (by positivity : 0 ≤ 1/(2/(2-j)))).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),show 1/(2/(2-j)) = 1-j/2 by field_simp]

end Unified.Local16.Weighted
