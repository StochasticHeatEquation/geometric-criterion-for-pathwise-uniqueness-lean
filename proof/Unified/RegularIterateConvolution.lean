import SheTheorem.HeatKernel
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular

def conv (K F : ℝ × ℝ → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ z, K (p-z) * F z

variable {K F H : ℝ × ℝ → ℝ≥0∞}

theorem conv_eq (K F : ℝ × ℝ → ℝ≥0∞) : conv K F = F ⋆ₗ K := by
  funext p
  apply lintegral_congr
  intro z
  rw [sub_eq_neg_add,mul_comm]

theorem measurable_conv (hK : Measurable K) (hF : Measurable F) :
    Measurable (conv K F) := by
  rw [conv_eq]
  exact measurable_lconvolution _ hF hK

theorem conv_assoc (hK : Measurable K) (hF : Measurable F) (hH : Measurable H) :
    conv K (conv F H) = conv (conv K F) H := by
  simp only [conv_eq]
  exact (lconvolution_assoc hH hF hK).symm

theorem integral_conv (hK : Measurable K) (hF : Measurable F) :
    (∫⁻ p, conv K F p) = (∫⁻ z, K z) * (∫⁻ z, F z) := by
  unfold conv
  rw [lintegral_lintegral_swap]
  · have he (z) : (∫⁻ p, K (p-z) * F z) = (∫⁻ p, K p) * F z := by
      rw [lintegral_mul_const _ (show Measurable (fun p => K (p-z)) from
        hK.comp (measurable_id.sub measurable_const)),lintegral_sub_right_eq_self]
    simp_rw [he]
    exact lintegral_const_mul _ hF
  · exact ((hK.comp (measurable_fst.sub measurable_snd)).mul
      (hF.comp measurable_snd)).aemeasurable

private theorem cs (hK : Measurable K) (hF : Measurable F) :
    (∫⁻ z, K z * F z) ^ 2 ≤ (∫⁻ z, K z ^ 2) * ∫⁻ z, F z ^ 2 := by
  have he (a : ℝ≥0∞) : (a ^ (1/2:ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hK.aemeasurable hF.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_two] at h
  exact (pow_le_pow_left₀ zero_le h 2).trans_eq (by rw [mul_pow,he,he])

private theorem conv_square (hK : Measurable K) (p : ℝ × ℝ) :
    conv K K p ^ 2 ≤ (∫⁻ z, K z ^ 2)^2 := by
  have hm : Measurable (fun z => K (p-z)) := hK.comp (measurable_const.sub measurable_id)
  apply (cs hm hK).trans_eq
  rw [lintegral_sub_left_eq_self (fun z => K z ^ 2) p,sq]

private theorem sqrt_sq_le {a b : ℝ≥0∞} (h : a^2 ≤ b^2) : a ≤ b := by
  simpa only [← ENNReal.rpow_two,← ENNReal.rpow_mul,show (2:ℝ) * (1/2) = 1 by norm_num,
    ENNReal.rpow_one] using ENNReal.rpow_le_rpow h (show (0:ℝ) ≤ 1/2 by norm_num)

private theorem square_upgrade (hK : Measurable K) (p : ℝ × ℝ) :
    conv K K p ^ 2 ≤ conv (fun x => K x ^ (4/3:ℝ)) (fun x => K x ^ (4/3:ℝ)) p *
      (∫⁻ z, K z ^ (4/3:ℝ)) := by
  let R (s : ℝ) (z : ℝ × ℝ) := K z ^ s
  let P (s : ℝ) (z : ℝ × ℝ) := R s (p-z) * R s z
  have hm (s) : Measurable (R s) := hK.pow_const _
  have hp (s) : Measurable (P s) :=
    ((hm s).comp (measurable_const.sub measurable_id)).mul (hm s)
  have h1 (x : ℝ≥0∞) : x ^ (2/3:ℝ) * x ^ (1/3:ℝ) = x := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have h2 (x : ℝ≥0∞) : (x ^ (2/3:ℝ)) ^ 2 = x ^ (4/3:ℝ) := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul];norm_num
  have h3 (x : ℝ≥0∞) : (x ^ (1/3:ℝ)) ^ 2 = x ^ (2/3:ℝ) := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul];norm_num
  have hx := cs (hp (2/3)) (hp (1/3))
  have he (z) : P (2/3) z * P (1/3) z = K (p-z) * K z := by
    unfold P R
    rw [mul_mul_mul_comm,h1,h1]
  simp only [he] at hx
  simp only [P,R,mul_pow,h2,h3] at hx
  apply hx.trans
  apply mul_le_mul_right
  have hu := conv_square (hm (2/3)) p
  simpa only [R,h2,conv] using sqrt_sq_le hu

theorem integral_square_conv (hK : Measurable K)
    (h : (∫⁻ z, K z ^ (4/3:ℝ)) < ∞) :
    (∫⁻ p, conv K K p ^ 2) < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono (square_upgrade hK)) ?_
  have hm : Measurable (fun x => K x ^ (4/3:ℝ)) := hK.pow_const _
  rw [lintegral_mul_const _ (measurable_conv hm hm),integral_conv hm hm]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top h h) h

theorem conv_four (hK : Measurable K) (hF : Measurable F) (p : ℝ × ℝ) :
    conv K (conv K (conv K (conv K F))) p ≤
      (∫⁻ z, conv K K z ^ 2) * (∫⁻ z, F z) := by
  rw [conv_assoc hK hK (measurable_conv hK (measurable_conv hK hF)),
    conv_assoc hK hK hF,conv_assoc (measurable_conv hK hK) (measurable_conv hK hK) hF,
    ← lintegral_const_mul _ hF]
  exact lintegral_mono fun z =>
    mul_le_mul_left (sqrt_sq_le (conv_square (measurable_conv hK hK) (p-z))) _

end Unified.Regular
#print axioms Unified.Regular.integral_square_conv
#print axioms Unified.Regular.conv_four
