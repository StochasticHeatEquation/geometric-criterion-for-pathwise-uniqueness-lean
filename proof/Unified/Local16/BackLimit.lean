import Unified.Local16.ReverseExp
import Unified.Local16.Backward

/-! Compare the positive iterates with the backwards exponential. Twice
the exponent bounds the remainder geometrically on each finite path. -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} {f : ℝ≥0 × Ω → ℝ≥0∞} {s t : ℝ≥0} {ω : Ω}

def remScale (n : ℕ) := ENNReal.ofReal (((1:ℝ)/2)^n)

theorem remScale_step (n : ℕ) : remScale (n+1) * ENNReal.ofReal 2 = remScale n := by
  unfold remScale
  rw [← ENNReal.ofReal_mul (by positivity),pow_succ,mul_assoc]
  norm_num

theorem back_error (hf : Measurable (fun r => f (r,ω))) (hst : s ≤ t)
    (hfin : cum (fun r => f (r,ω)) t < ∞) (n : ℕ) :
    let g := fun r => f (r,ω)
    revExp g t 1 s ≤ back f t n (s,ω) + remScale n * revExp g t 2 s := by
  intro g
  have hm : Measurable (revExp g t 2) :=
    (measurable_const.mul (measurable_const.sub
      (cum_mono g).measurable.ennreal_toReal)).exp.ennreal_ofReal
  induction n generalizing s with
  | zero =>
    have h := ENNReal.toReal_mono hfin.ne (cum_mono g hst)
    simp only [back,remScale,pow_zero,ENNReal.ofReal_one,one_mul]
    refine le_trans ?_ le_add_self
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  | succ n ih =>
    have h₁ := reverse_expand hst hf hfin (c := 1) zero_le_one
    have h₂ := reverse_expand hst hf hfin (c := 2) (by norm_num)
    rw [ENNReal.ofReal_one,one_mul] at h₁
    rw [h₁,h₂,back,mul_add (remScale _),← mul_assoc (remScale _),remScale_step]
    rw [← add_assoc,add_right_comm _ (remScale (n+1) * 1)]
    refine le_trans ?_ le_self_add
    dsimp only
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    have hme : Measurable (fun r => remScale n * (revExp g t 2 r * g r)) :=
      measurable_const.mul (hm.mul hf)
    rw [← lintegral_const_mul' _ _ (show remScale n ≠ ∞ from ENNReal.ofReal_ne_top),
      ← lintegral_add_right _ hme]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h := mul_le_mul_left (ih hr.2) (g r)
    rwa [add_mul,mul_assoc (remScale _)] at h

theorem back_lower (hf : Measurable (fun r => f (r,ω))) (hst : s ≤ t)
    (hfin : cum (fun r => f (r,ω)) t < ∞) :
    revExp (fun r => f (r,ω)) t 1 s ≤ ⨆ n, back f t n (s,ω) := by
  let g := fun r => f (r,ω)
  let H := ⨆ n, back f t n (s,ω)
  let x := exp (2 * ((cum g t).toReal - (cum g s).toReal))
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he : Tendsto (fun n => H + remScale n * revExp g t 2 s) atTop (𝓝 H) := by
    have h' := (tendsto_const_nhds (x := H)).add
      (ENNReal.tendsto_ofReal (h.mul_const x))
    have heq (n : ℕ) : ENNReal.ofReal (((1:ℝ)/2)^n * x) =
        remScale n * revExp g t 2 s := ENNReal.ofReal_mul (by positivity)
    simpa only [zero_mul,ENNReal.ofReal_zero,add_zero,heq] using h'
  exact ge_of_tendsto he (Eventually.of_forall fun n =>
    (back_error hf hst hfin n).trans (add_le_add (le_iSup (fun k => back f t k (s,ω)) n) le_rfl))

end Unified.Local16
