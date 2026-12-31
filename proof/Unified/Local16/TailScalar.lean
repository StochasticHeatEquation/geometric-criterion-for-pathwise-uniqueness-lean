import Unified.Local16.BackBound
import Unified.Local16.FractionBalance

/-! Pathwise fractional bound on a lower-tail event. -/
open MeasureTheory Set Filter Topology Real Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

theorem tail_scalar {x y d q r c u z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (hq : q < 1) (hu : 0 ≤ u)
    (hr : (1-q) * c ≤ r) (he : z < log (x/d) - log (y/d) + c*u) :
    y ≤ exp (-(1-q)*z) * (y^q * exp (r*u) * x^(1-q)) := by
  rw [log_div hx.ne' hd.ne',log_div hy.ne' hd.ne'] at he
  have h := mul_lt_mul_of_pos_left he (sub_pos.mpr hq)
  have h' := mul_le_mul_of_nonneg_right hr hu
  rw [Real.rpow_def_of_pos hy,Real.rpow_def_of_pos hx,← exp_add,← exp_add,← exp_add]
  exact (exp_log hy).symm.le.trans (exp_le_exp.mpr (by linarith))

variable {Ω : Type*} [m : MeasurableSpace Ω] {a : Index} {R : Ω → ℝ≥0 → ℝ → ℝ}
    {s t : ℝ≥0} {q : ℝ}

omit m in
theorem frac_cum (a : Index) (R : Ω → ℝ≥0 → ℝ → ℝ) (q : ℝ) (t : ℝ≥0) (ω : Ω) :
    cum (fun r => fracCost a q R (r,ω)) t =
      ENNReal.ofReal (fracRate a q) * amplitudeClock a R 0 t ω := by
  unfold cum fracCost
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem back_clock (hq : 0 < q) (hq' : q < 1) (hf : Measurable (fracCost a q R))
    (hst : s ≤ t) {ω : Ω} (ht : amplitudeClock a R 0 t ω < ∞) :
    ENNReal.ofReal (exp (fracRate a q * ((amplitudeClock a R 0 t ω).toReal -
      (amplitudeClock a R 0 s ω).toReal))) ≤ backSum (fracCost a q R) s t ω := by
  have hfin : cum (fun r => fracCost a q R (r,ω)) t < ∞ :=
    (frac_cum ..).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht)
  have h := back_lower (f := fracCost a q R) (hf.comp measurable_prodMk_right) hst hfin
  simp only [revExp,frac_cum,ENNReal.toReal_mul,ENNReal.toReal_ofReal (fracRate_pos a hq hq').le,
    one_mul,← mul_sub] at h
  exact h

theorem tail_path (hq : 0 < q) (hq' : q < 1)
    (hr : (1-q) * (c₁ a/2) < fracRate a q) (hf : Measurable (fracCost a q R))
    (hst : s ≤ t) {ω : Ω} (ht : amplitudeClock a R 0 t ω < ∞)
    {x y d z : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (he : z < log (x/d) - log (y/d) + (c₁ a/2) *
      ((amplitudeClock a R 0 t ω).toReal - (amplitudeClock a R 0 s ω).toReal)) :
    ENNReal.ofReal y ≤ ENNReal.ofReal (exp (-(1-q)*z)) *
      (ENNReal.ofReal (y^q) * backSum (fracCost a q R) s t ω * ENNReal.ofReal (x^(1-q))) := by
  have hm : amplitudeClock a R 0 s ω ≤ amplitudeClock a R 0 t ω :=
    lintegral_mono_set (Ioc_subset_Ioc_right hst)
  have h := ENNReal.ofReal_le_ofReal (tail_scalar hx hy hd hq'
    (sub_nonneg.mpr (ENNReal.toReal_mono ht.ne hm)) hr.le he)
  rw [ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)] at h
  exact h.trans (mul_le_mul_right (mul_le_mul_left
    (mul_le_mul_right (back_clock hq hq' hf hst ht) _) _) _)

end Unified.Local16
