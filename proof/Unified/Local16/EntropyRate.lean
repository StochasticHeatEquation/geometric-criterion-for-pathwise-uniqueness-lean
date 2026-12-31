import Unified.Local16.EntropyGenerator

/-! Conversion of the absolute entropy source to the relative clock.
Where the pre-jump mass vanishes, finiteness forces the source to vanish. -/
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
  {A : Set ℝ} {ξ γ : ℝ} {p : ℝ≥0 × Ω}

theorem relative_rate_eq (a : Index) (hp : 0 < leftGap X Y p) :
    powerRate a (relative A ξ γ X Y u v) p =
      powerRate a (positiveGap A ξ γ u v) p / ENNReal.ofReal (leftGap X Y p ^ a.val) := by
  have ha := (zero_lt_one.trans a.property.1).le
  have hn := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp a.val)).ne'
  rw [powerRate,powerRate,div_eq_mul_inv,← lintegral_mul_const' _ _ hn]
  refine lintegral_congr fun y => ?_
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (relative_nonneg ..),
    abs_of_nonneg (show 0 ≤ positiveGap A ξ γ u v p.2 p.1 y from le_max_right ..)]
  change ENNReal.ofReal (positiveGap A ξ γ u v p.2 p.1 y / leftGap X Y p) ^ a.val = _
  rw [ENNReal.ofReal_div_of_pos hp,ENNReal.div_rpow_of_nonneg _ _ ha,
    ENNReal.ofReal_rpow_of_nonneg hp.le ha,div_eq_mul_inv]

theorem entropy_rate_eq (a : Index) (X Y : Paths.Process Ω) (H : Ω → ℝ≥0 → ℝ → ℝ)
    (G : Ω → ℝ≥0 → ℝ → ℝ) (p : ℝ≥0 × Ω)
    (he : 0 < leftGap X Y p → powerRate a G p =
      powerRate a H p / ENNReal.ofReal (leftGap X Y p ^ a.val))
    (hf : powerRate a H p < ∞)
    (hc : entropyPrice a (leftGap X Y p) * ENNReal.ofReal (powerRate a H p).toReal < ∞) :
    entropyPrice a (leftGap X Y p) * ENNReal.ofReal (powerRate a H p).toReal =
      ENNReal.ofReal (c₁ a) * (ENNReal.ofReal (leftGap X Y p) * powerRate a G p) := by
  have hn : 0 ≤ leftGap X Y p := ENNReal.toReal_nonneg
  rcases hn.eq_or_lt with h|h
  · rw [← h,entropyPrice_zero,ENNReal.ofReal_zero,zero_mul,mul_zero]
    rw [← h,entropyPrice_zero] at hc
    by_cases he : ENNReal.ofReal (powerRate a H p).toReal = 0
    · rw [he,mul_zero]
    · exact (hc.ne (ENNReal.top_mul he)).elim
  · rw [entropyPrice_pos a h,ENNReal.ofReal_toReal hf.ne,he h,
      ENNReal.ofReal_mul (log_constants a).1.le,
      ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos h _),div_eq_mul_inv,div_eq_mul_inv]
    ac_rfl

end Unified.Local16
