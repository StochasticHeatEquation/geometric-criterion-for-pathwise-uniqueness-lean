import Unified.Local17.ShortAtom

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Short

variable {D δ b a j : ℝ} (x : ℝ)

theorem weight_integral (hD : 1 ≤ D-δ) (hu : D-b ≤ 128) {r : ℝ} (hr : 0 < r) :
    (∫⁻ p, ENNReal.ofReal (w D x p) ^ r ∂strip b δ) ≤ ENNReal.ofReal (factor r * 128) * ENNReal.ofReal (δ-b) := by
  unfold strip
  rw [lintegral_prod _ (((measurable_w D x).ennreal_ofReal.pow_const r).aemeasurable)]
  trans ∫⁻ _ in Ioo b δ, ENNReal.ofReal (factor r * 128)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : 1 ≤ D-t := by linarith [ht.2]
    have he := heat_slice hr (show 0 < D-t by linarith) x
    simp only [w,he]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_self_of_one_le ht' (by linarith)).trans
      (show D-t ≤ 128 by linarith [ht.1])) (by unfold factor; positivity)
  · rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      Real.volume_Ioo]

def exponent (a j : ℝ) := (a-j) * (2/(2-j))

def holderC (a j : ℝ) :=
  ENNReal.ofReal (factor (exponent a j) * 128) ^ (1/(2/(2-j)) : ℝ)

theorem holderC_finite (hj : j < 2) (a : ℝ) : holderC a j ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by have := sub_pos.mpr hj; positivity) ENNReal.ofReal_ne_top

theorem clock_holder (hD : 1 ≤ D-δ) (hu : D-b ≤ 128) (ha : a ≤ 2)
    (hj : 0 < j) (hja : j < a) {U : ℝ × ℝ → ℝ≥0∞} (hm : Measurable U) :
    (∫⁻ p, U p^j * ENNReal.ofReal (w D x p)^(a-j) ∂strip b δ) ≤
      ((∫⁻ p, U p ^ (2:ℝ) ∂strip b δ) ^ (1/2:ℝ)) ^ j *
        (holderC a j * ENNReal.ofReal (δ-b) ^ (1-j/2:ℝ)) := by
  have hj2 := hja.trans_le ha
  have hp : 0 < 2-j := sub_pos.mpr hj2
  have hq := sub_pos.mpr hja
  have hpair : Real.HolderConjugate (2/j) (2/(2-j)) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hj).mpr hj2,by field_simp; ring⟩
  let B := fun p => ENNReal.ofReal (w D x p)^(a-j)
  have hb : Measurable B := (measurable_w D x).ennreal_ofReal.pow_const _
  have he : 0 < exponent a j := by unfold exponent; positivity
  apply (ENNReal.lintegral_mul_le_Lp_mul_Lq (strip b δ) hpair
    (hm.pow_const j).aemeasurable hb.aemeasurable).trans
  unfold B holderC
  have hd : 1/(2/(2-j)) = 1-j/2 := by field_simp
  rw [← hd, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/(2/(2-j)))]
  simp_rw [← ENNReal.rpow_mul,show j*(2/j) = 2 by field_simp,
    show 1/(2/j) = 1/2*j by field_simp,show (a-j)*(2/(2-j)) = exponent a j from rfl]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (weight_integral x hD hu he)
    (by positivity)) _

end Unified.Local17.Short

#check Unified.Local17.Short.weight_integral
#print axioms Unified.Local17.Short.weight_integral
#check Unified.Local17.Short.exponent
#print axioms Unified.Local17.Short.exponent
#check Unified.Local17.Short.holderC
#print axioms Unified.Local17.Short.holderC
#check Unified.Local17.Short.holderC_finite
#print axioms Unified.Local17.Short.holderC_finite
#check Unified.Local17.Short.clock_holder
#print axioms Unified.Local17.Short.clock_holder
