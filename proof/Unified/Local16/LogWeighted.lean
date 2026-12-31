import Unified.Local16.LogClock
import Unified.Local16.Drift

/-! Weighted time tests for the predictable log-square clock. -/
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable (a : Index) {Ω : Type*} {H : Ω → ℝ≥0 → ℝ → ℝ}

def testedClock (H : Ω → ℝ≥0 → ℝ → ℝ) (W : ℝ≥0 × Ω → ℝ) (T : ℝ≥0) (ω : Ω) :=
  ∫⁻ s in Ioc 0 T, ENNReal.ofReal (W (s,ω)) *
    (∫⁻ y, ‖H ω s y‖ₑ ^ a.val ∂volume) ∂timeMeasure

theorem weighted_log_square (W : ℝ≥0 × Ω → ℝ) (ω : Ω) (T : ℝ≥0)
    (hp : ∀ s y, 0 ≤ H ω s y)
    (hm : Measurable (fun p : Point => H ω p.1 p.2.1 * p.2.2))
    (hw : Measurable (fun p : Point => W (p.1,ω))) :
    (∫⁻ p in before T, ENNReal.ofReal (W (p.1,ω)) *
      ENNReal.ofReal (logSquare (H ω p.1 p.2.1 * p.2.2)) ∂intensity a) =
      ENNReal.ofReal (c₂ a) * testedClock a H W T ω := by
  have hf : Measurable logSquare := by unfold logSquare; fun_prop
  have hc := (hf.comp hm).ennreal_ofReal
  have hi := hw.ennreal_ofReal.mul hc
  erw [Control.before_intensity,lintegral_prod _ hi.aemeasurable,testedClock,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_left_comm]
  congr 1
  erw [lintegral_prod _ (hc.comp measurable_prodMk_left).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  have he := marks_scale a hf.ennreal_ofReal (by simp [logSquare]) (hp s y)
  rw [← ofReal_integral_eq_lintegral_ofReal (logSquare_integrable a)
    ((marks_pos a).mono fun _ hz => (logDrift_pos hz).le.trans (logDrift_le hz))] at he
  rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hp s y),
    ENNReal.ofReal_rpow_of_nonneg (hp s y) (zero_lt_one.trans a.property.1).le,
    mul_comm (ENNReal.ofReal (c₂ a))]
  exact he

end Unified.Local16
