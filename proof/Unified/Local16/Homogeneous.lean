import Unified.Local16.SmallJump
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Homogeneity of the original mark law for nonnegative integrals,
including an infinite integral and the vanishing amplitude case. -/
open MeasureTheory Set Filter Unified.Stable
open scoped ENNReal
noncomputable section
namespace Unified.Local16

variable (a : Index) {r : ℝ}

theorem density_scale (hr : 0 < r) {z : ℝ} (hz : 0 < z) :
    r ^ a.val * r * density a (r*z) = density a z := by
  rw [density,density,Real.mul_rpow hr.le hz.le]
  have he : r ^ a.val * r * r ^ (-1 - a.val) = 1 := by
    rw [← Real.rpow_add_one hr.ne',← Real.rpow_add hr,
      show a.val+1+(-1-a.val) = 0 by ring,Real.rpow_zero]
  calc
    _ = coefficient a * (r ^ a.val * r * r ^ (-1 - a.val)) * z ^ (-1 - a.val) := by ring
    _ = _ := by rw [he,mul_one]

theorem marks_scale {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h₀ : f 0 = 0)
    (hr : 0 ≤ r) :
    (∫⁻ z, f (r*z) ∂marks a) = ENNReal.ofReal (r ^ a.val) * ∫⁻ z, f z ∂marks a := by
  rcases hr.eq_or_lt with h|hr
  · subst r
    simp [h₀,Real.zero_rpow (zero_lt_one.trans a.property.1).ne']
  have hd := (measurable_density a).ennreal_ofReal
  have hm : Measurable (fun z => r*z) := measurable_const_mul r
  have he : (fun z => r*z) ⁻¹' Ioi 0 = Ioi (0:ℝ) := by
    ext z
    exact mul_pos_iff_of_pos_left hr
  have hm' : Measurable (fun z => f (r*z)) := hf.comp hm
  rw [marks,lintegral_withDensity_eq_lintegral_mul _ hd hm',
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  conv_rhs =>
    rw [← Real.smul_map_volume_mul_left hr.ne',abs_of_pos hr,Measure.restrict_smul,
      lintegral_smul_measure,smul_eq_mul,Measure.restrict_map hm measurableSet_Ioi,he,
      lintegral_map (hd.mul hf) hm]
  rw [← mul_assoc,← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  dsimp only [Pi.mul_apply]
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le,
    ← ENNReal.ofReal_mul (mul_pos (Real.rpow_pos_of_pos hr _) hr).le,
    density_scale a hr hz]

end Unified.Local16
