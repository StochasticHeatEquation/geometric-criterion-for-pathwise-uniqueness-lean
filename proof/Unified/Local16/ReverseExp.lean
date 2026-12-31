import Unified.Local16.ClockExpand

/-! Exponential of the remaining clock, integrated backwards. -/
open MeasureTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

theorem reverse_primitive {f : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (c : ℝ) :
    let K := fun x => ∫ r in (0:ℝ)..x, f r
    let U := fun x => exp (c * (K t - K x))
    IntegrableOn (fun x => U x * (c * f x)) (Ioc s t) ∧
    (∫ x in Ioc s t, U x * (c * f x)) = U s - 1 := by
  intro K U
  obtain ⟨hi,he⟩ := exp_primitive hs hst hf (-c)
  have h : (fun x => U x * (c * f x)) =
      fun x => -exp (c * K t) * (exp (-c * K x) * (-c * f x)) := by
    funext x
    unfold U
    rw [mul_sub,sub_eq_add_neg,exp_add,neg_mul c (K x)]
    ring
  change (∫ x in Ioc s t, exp (-c * K x) * (-c * f x)) =
    exp (-c * K t) - exp (-c * K s) at he
  rw [h,integral_const_mul,he]
  refine ⟨hi.const_mul _,?_⟩
  unfold U
  rw [mul_sub c,sub_eq_add_neg (c * K t) (c * K s),exp_add,neg_mul c (K t),neg_mul c (K s),
    exp_neg (c * K t)]
  have he' := (exp_pos (c * K t)).ne'
  field_simp
  ring

def revExp (f : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) (c : ℝ) (r : ℝ≥0) :=
  ENNReal.ofReal (exp (c * ((cum f t).toReal - (cum f r).toReal)))

theorem reverse_expand {s t : ℝ≥0} (hst : s ≤ t) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f)
    (hfin : cum f t < ∞) {c : ℝ} (hc : 0 ≤ c) :
    revExp f t c s = 1 + ENNReal.ofReal c *
      ∫⁻ r in Ioc s t, revExp f t c r * f r ∂timeMeasure := by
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
  obtain ⟨hi',he⟩ := reverse_primitive s.coe_nonneg (NNReal.coe_le_coe.mpr hst) hi c
  let U := fun x => exp (c * (K t - K x))
  have hn (x) : 0 ≤ U x * (c * (g x).toReal) :=
    mul_nonneg (exp_pos _).le (mul_nonneg hc ENNReal.toReal_nonneg)
  have hm : Measurable (revExp f t c) :=
    (measurable_const.mul (measurable_const.sub
      (cum_mono f).measurable.ennreal_toReal)).exp.ennreal_ofReal
  rw [time_change (f := fun r => revExp f t c r * f r) (hm.mul hf),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have heq : (∫⁻ y in Ioc (s:ℝ) t, ENNReal.ofReal c *
      (revExp f t c y.toNNReal * f y.toNNReal)) =
      ENNReal.ofReal (∫ y in Ioc (s:ℝ) t, U y * (c * (g y).toReal)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn)]
    apply lintegral_congr_ae
    have hf' := ae_lt_top hg (hb t le_rfl).ne
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left s.coe_nonneg) hf'] with y hy hy'
    have h := hk y.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hy.2)
    rw [Real.coe_toNNReal _ (s.coe_nonneg.trans hy.1.le)] at h
    change ENNReal.ofReal c * (revExp f t c y.toNNReal * g y) =
      ENNReal.ofReal (U y * (c * (g y).toReal))
    simp only [U,revExp,h,hk t le_rfl,ENNReal.ofReal_mul (exp_pos _).le,
      ENNReal.ofReal_mul hc,ENNReal.ofReal_toReal hy'.ne]
    ac_rfl
  rw [heq,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (integral_nonneg hn)]
  unfold revExp
  rw [← hk t le_rfl,← hk s hst]
  exact congrArg ENNReal.ofReal (eq_add_of_sub_eq' he.symm)

end Unified.Local16
