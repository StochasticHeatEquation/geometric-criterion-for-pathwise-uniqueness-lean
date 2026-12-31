import Unified.Local16.ExpHeightMean

open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Weighted

def heatCost (d : ℝ) := 2 * Real.sqrt (2 * Real.pi * (2*d))
def sliceCost (d : ℝ) := ENNReal.ofReal (factor 2 * (2*d)^((1-2)/2:ℝ)) ^ (1/2:ℝ)

theorem heatCost_nn (d : ℝ) : 0 ≤ heatCost d := by unfold heatCost; positivity

theorem sliceCost_ne (d : ℝ) : sliceCost d ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

theorem third_product {d s : ℝ} (hd : 16 ≤ d) (hs : 0 ≤ s) (ht : s ≤ 1) (x : ℝ) :
    heatKernel (d/3) x ≤ heatCost d * w d (s,x) * heatKernel (2*d) x := by
  have hp : 0 < d/3 := by linarith
  have hr : 0 < d/2-s := by linarith
  have hd' : 0 < d := by linarith
  have ha : (Real.sqrt (2*Real.pi*(d/3)))⁻¹ ≤ 2 * (Real.sqrt (2*Real.pi*(d/2-s)))⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),
      mul_comm _ (2:ℝ)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 4*(d/3)-(d/2-s) by linarith)]
  have he : -(x^2)/(2*(d/3)) ≤ -(x^2)/(2*(d/2-s)) + -(x^2)/(2*(2*d)) := by
    rw [neg_div,neg_div,neg_div,← neg_add,neg_le_neg_iff,← le_sub_iff_add_le]
    rw [show x^2/(2*(d/3)) - x^2/(2*(2*d)) = x^2/(4*d/5) by field_simp; ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hh := mul_le_mul ha (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
  rw [Real.exp_add] at hh
  simp only [w,heatCost,heatKernel,ite_eq_left hp,ite_eq_left hr,
    ite_eq_left (by positivity : 0 < 2*d)]
  apply hh.trans_eq
  have hh' : Real.sqrt (2 * Real.pi * (2*d)) ≠ 0 := by positivity
  field_simp

theorem pair_strip {d : ℝ} (hd : 0 < d) (T : ℝ≥0) {U : ℝ × ℝ → ℝ≥0∞} (hm : Measurable U) :
    (∫⁻ p, U p * ENNReal.ofReal (heatKernel (2*d) p.2) ∂strip 0 T) ≤
      l2 T U * (sliceCost d * ENNReal.ofReal T ^ (1/2:ℝ)) := by
  have hp : 0 < 2*d := by positivity
  have hv : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (heatKernel (2*d) p.2)) :=
    ((continuous_heatKernel hp).measurable.comp measurable_snd).ennreal_ofReal
  apply (ENNReal.lintegral_mul_le_Lp_mul_Lq (strip 0 T) Real.HolderConjugate.two_two
    hm.aemeasurable hv.aemeasurable).trans_eq
  have he := heat_slice (by norm_num : (0:ℝ) < 2) hp 0
  simp only [zero_sub,heatKernel_neg] at he
  unfold l2 sliceCost strip
  congr 1
  rw [lintegral_prod _ (hv.pow_const (2:ℝ)).aemeasurable]
  simp only [he,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]

end Unified.Local16.Weighted
