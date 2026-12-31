import Unified.Local16.ClockDerivative

/-! Expand the absolutely continuous exponential in nonnegative form
so that projection at a predictable time needs no moment of the clock. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

def cum (f : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) := ∫⁻ r in Ioc 0 t, f r ∂timeMeasure

theorem cum_mono (f : ℝ≥0 → ℝ≥0∞) : Monotone (cum f) :=
  fun _ _ h => lintegral_mono_set (Ioc_subset_Ioc_right h)

theorem cum_expand {s t : ℝ≥0} (hst : s ≤ t) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f)
    (hfin : cum f t < ∞) {c : ℝ} (hc : 0 ≤ c) :
    let E := fun r => ENNReal.ofReal (Real.exp (c * (cum f r).toReal))
    E t = E s + ∫⁻ r in Ioc s t, E r * ENNReal.ofReal (c * (f r).toReal) ∂timeMeasure := by
  intro E
  let g := fun y : ℝ => f y.toNNReal
  let K := fun x => ∫ y in (0:ℝ)..x, (g y).toReal
  have hg : Measurable g := hf.comp measurable_real_toNNReal
  have hl (r : ℝ≥0) : cum f r = ∫⁻ y in Ioc 0 (r:ℝ), g y := time_change hf 0 r
  have hb (r : ℝ≥0) (hr : r ≤ t) : (∫⁻ y in Ioc 0 (r:ℝ), g y) < ∞ :=
    (hl r).symm.trans_lt ((cum_mono f hr).trans_lt hfin)
  have hk (r : ℝ≥0) (hr : r ≤ t) : K r = (cum f r).toReal := by
    unfold K
    rw [hl,intervalIntegral.integral_of_le r.coe_nonneg,
      integral_toReal hg.aemeasurable (ae_lt_top hg (hb r hr).ne)]
  have hi : IntervalIntegrable (fun y => (g y).toReal) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
      (integrable_toReal_of_lintegral_ne_top hg.aemeasurable (hb t le_rfl).ne)
  obtain ⟨hi',he⟩ := exp_primitive s.coe_nonneg (NNReal.coe_le_coe.mpr hst) hi c
  let U := fun x => Real.exp (c * K x)
  have hn (x) : 0 ≤ U x * (c * (g x).toReal) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg hc ENNReal.toReal_nonneg)
  have hme : Measurable E :=
    (measurable_const.mul (cum_mono f).measurable.ennreal_toReal).exp.ennreal_ofReal
  have hmt : Measurable (fun r => E r * ENNReal.ofReal (c * (f r).toReal)) :=
    hme.mul (measurable_const.mul hf.ennreal_toReal).ennreal_ofReal
  rw [time_change hmt]
  have heq : (∫⁻ r in Ioc (s:ℝ) t, E r.toNNReal *
      ENNReal.ofReal (c * (f r.toNNReal).toReal)) =
      ENNReal.ofReal (∫ y in Ioc (s:ℝ) t, U y * (c * (g y).toReal)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have h := hk y.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hy.2)
    rw [Real.coe_toNNReal _ (s.coe_nonneg.trans hy.1.le)] at h
    simp only [E,← h,K,g,ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [heq,← ENNReal.ofReal_add (Real.exp_pos _).le (integral_nonneg hn)]
  change ENNReal.ofReal (Real.exp (c * (cum f t).toReal)) = _
  rw [← hk t le_rfl,← hk s hst]
  exact congrArg ENNReal.ofReal (eq_add_of_sub_eq' he.symm)

end Unified.Local16
