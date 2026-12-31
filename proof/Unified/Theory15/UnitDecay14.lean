import Weighted.Kernel
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.LIntegral

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Weighted (unitBox bridge factor heat_slice)
namespace Unified.Theory15.UnitNoise14

def wt (r y : ℝ) := heatKernel (4-2*r) (0-y)
def kernel (v y : ℝ) (p : ℝ × ℝ) :=
  heatKernel (p.1-v) (p.2-y) * wt p.1 p.2 / wt v y
def rate (y : ℝ) := (1+|y|)^2/32
def sliceC := 2 * Real.exp 1 * factor 2 * Real.sqrt 2
def energyC := sliceC * Real.sqrt 32 * Real.Gamma (1/2)

variable {v t h D : ℝ}

theorem ratio (hh : 0 < h) (hh' : h ≤ 1) (hl : 2 ≤ D-h) (hu : D ≤ 4) (y : ℝ) :
    (heatKernel (D-h) (0-y) / heatKernel D (0-y))^2 ≤
      2 * Real.exp 1 * Real.exp (-rate y * h) := by
  have hd : 0 < D := by linarith
  have hp : 0 < D-h := by linarith
  have hd' : 0 < Real.pi := Real.pi_pos
  have eq : (heatKernel (D-h) (0-y) / heatKernel D (0-y))^2 =
      D/(D-h) * Real.exp (-(h*y^2)/(D*(D-h))) := by
    rw [heatKernel,if_pos hp,heatKernel,if_pos hd,div_pow,mul_pow,mul_pow,
      inv_pow,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    rw [show -(h*y^2)/(D*(D-h)) =
      (-(0-y)^2/(2*(D-h)) + -(0-y)^2/(2*(D-h))) -
      (-(0-y)^2/(2*D) + -(0-y)^2/(2*D)) by field_simp <;> ring,
      Real.exp_sub,Real.exp_add,Real.exp_add,← sq,← sq]
    field_simp <;> ring
  have hden : D*(D-h) ≤ 16 := by
    exact (mul_le_mul hu (by linarith : D-h ≤ 4) hp.le (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by norm_num)
  have hex : -(h*y^2)/(D*(D-h)) ≤ 1 + -rate y * h := by
    have he : h*y^2/16 ≤ h*y^2/(D*(D-h)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hy : (1+|y|)^2 ≤ 2+2*y^2 := by nlinarith [sq_abs y,sq_nonneg (1-|y|)]
    rw [neg_div]; unfold rate
    nlinarith [mul_le_mul_of_nonneg_right hy hh.le]
  rw [eq,mul_assoc (2:ℝ),← Real.exp_add]
  exact mul_le_mul ((div_le_iff₀ hp).mpr (by linarith))
    (Real.exp_le_exp.mpr hex) (Real.exp_pos _).le (by norm_num)

theorem variance {a : ℝ} (hh : 0 < h) (ha : h ≤ a) :
    (a*h/(a+h))^(-(1/2:ℝ)) ≤ Real.sqrt 2 * h^(-(1/2:ℝ)) := by
  have hp := hh.trans_le ha
  have hv : h/2 ≤ a*h/(a+h) := (le_div_iff₀ (by positivity)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_right ha hh.le])
  rw [Real.rpow_neg (by positivity),Real.rpow_neg hh.le,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  refine (inv_anti₀ (by positivity : 0 < Real.sqrt (h/2)) (Real.sqrt_le_sqrt hv)).trans_eq ?_
  rw [Real.sqrt_div hh.le, inv_div,div_eq_mul_inv]

theorem slice (hv : 0 ≤ v) (ht : v < t) (ht' : t < 1) (y : ℝ) :
    (∫⁻ x, ENNReal.ofReal (kernel v y (t,x))^(2:ℝ)) ≤
      ENNReal.ofReal (sliceC * ((t-v)^(-(1/2:ℝ)) * Real.exp (-rate y * (t-v)))) := by
  let a := 4-2*t
  let h := t-v
  let b := heatKernel (a+h) (0-y) / heatKernel (4-2*v) (0-y)
  have hh : 0 < h := sub_pos.mpr ht
  have ha : h ≤ a := by unfold a h; linarith
  have ha0 := hh.trans_le ha
  have hb : 0 ≤ b := div_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)
  have hs := heatKernel_pos (add_pos ha0 hh) (0-y)
  have eq (x : ℝ) : kernel v y (t,x) =
      b * heatKernel (a*h/(a+h)) ((h*0+a*y)/(a+h)-x) := by
    rw [← bridge ha0 hh 0 x y]
    change heatKernel h (x-y) * heatKernel a (0-x) / heatKernel (4-2*v) (0-y) = _
    unfold b
    have hd := heatKernel_pos (show 0 < 4-2*v by linarith) (0-y)
    field_simp <;> ring
  have hc : 0 ≤ factor 2 := by unfold factor; positivity
  have hr := ratio (D:=4-2*v) hh (by unfold h; linarith)
    (by unfold h; linarith) (by linarith) y
  rw [show 4-2*v-h = a+h by unfold a h; ring] at hr
  simp_rw [eq,ENNReal.ofReal_mul hb,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
    heat_slice (p:=2) (r:=a*h/(a+h)) (by norm_num) (by positivity),show (1-(2:ℝ))/2 = -(1/2) by norm_num,
    ENNReal.rpow_two,← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul hr
    (mul_le_mul_of_nonneg_left (variance hh ha) hc) (by positivity) (by positivity)).trans_eq ?_)
  unfold sliceC h
  ring

theorem lag (v y : ℝ) :
    (∫⁻ t in Ioi v, ENNReal.ofReal ((t-v)^(-(1/2:ℝ)) * Real.exp (-rate y * (t-v)))) =
      ENNReal.ofReal (Real.sqrt 32 / (1+|y|) * Real.Gamma (1/2)) := by
  let f := fun t : ℝ => ENNReal.ofReal (t^(-(1/2:ℝ)) * Real.exp (-rate y * t))
  have hs : (∫⁻ t in Ioi v, f (t-v)) = ∫⁻ t in Ioi (0:ℝ), f t := by
    rw [← lintegral_indicator measurableSet_Ioi,← lintegral_indicator measurableSet_Ioi,
      ← lintegral_sub_right_eq_self ((Ioi (0:ℝ)).indicator f) v]
    apply lintegral_congr
    intro t
    simp [Set.indicator,sub_pos]
  have hb : 0 < rate y := by unfold rate; positivity
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (-1:ℝ) < -(1/2)) (by norm_num : (0:ℝ)<1) hb
  have hg := integral_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (0:ℝ)<1) (by norm_num : (-1:ℝ)< -(1/2)) hb
  simp only [Real.rpow_one,div_one,mul_one,show -(1/2:ℝ)+1=1/2 by norm_num] at hi hg
  change (∫⁻ t in Ioi v, f (t-v)) = _
  rw [hs]
  unfold f
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le),
    hg,Real.rpow_neg hb.le,← Real.sqrt_eq_rpow]
  unfold rate
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity),inv_div]

theorem energy_nonneg : 0 ≤ energyC :=
  mul_nonneg (by unfold sliceC factor; positivity)
    (Real.Gamma_pos_of_pos (by norm_num)).le

theorem energy (hv : 0 ≤ v) (y : ℝ) :
    (∫⁻ p, ENNReal.ofReal (kernel v y p)^(2:ℝ) ∂unitBox) ≤
      ENNReal.ofReal (energyC / (1+|y|)) := by
  have hm : Measurable (kernel v y) := by
    unfold kernel wt heatKernel
    apply Measurable.div_const
    apply Measurable.mul
    · apply Measurable.ite (measurableSet_lt measurable_const (measurable_fst.sub_const v))
      · fun_prop
      · exact measurable_const
    · apply Measurable.ite (measurableSet_lt measurable_const
        (show Measurable (fun p : ℝ × ℝ => 4-2*p.1) by fun_prop))
      · fun_prop
      · exact measurable_const
  have hc : 0 ≤ sliceC := by unfold sliceC factor; positivity
  let f := fun t : ℝ => ENNReal.ofReal ((t-v)^(-(1/2:ℝ)) * Real.exp (-rate y * (t-v)))
  unfold unitBox
  rw [lintegral_prod _ ((hm.ennreal_ofReal.pow_const (2:ℝ)).aemeasurable)]
  trans ∫⁻ t in Ioo (0:ℝ) 1, (Ioi v).indicator (fun s => ENNReal.ofReal sliceC * f s) t
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases h : v < t
    · rw [indicator_of_mem (show t ∈ Ioi v from h)]
      simpa only [ENNReal.ofReal_mul hc, f] using slice hv h ht.2 y
    · have hz (x : ℝ) : kernel v y (t,x) = 0 := by
        simp [kernel, heatKernel, not_lt.mpr (sub_nonpos.mpr (le_of_not_gt h))]
      simp [hz, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2)]
  · refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    rw [lintegral_indicator measurableSet_Ioi,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold f
    rw [lag, ← ENNReal.ofReal_mul hc]
    apply le_of_eq
    apply congrArg ENNReal.ofReal
    unfold energyC
    ring

def decay (p : ℝ × ℝ) := (Real.sqrt (1+|p.2|))⁻¹

end Unified.Theory15.UnitNoise14
