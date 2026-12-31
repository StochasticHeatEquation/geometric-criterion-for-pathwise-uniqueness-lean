import SheTheorem.ConvolutionEnergy

noncomputable section
open MeasureTheory SheTheorem
namespace Unified.Translation

def difference (r x z y : ℝ) := heatKernel r (x-y) - heatKernel r (z-y)

/-- Spatial part of the reviewed estimate, including the endpoint. -/
def spatial (a r x z : ℝ) := ∫ y, |difference r x z y| ^ a

theorem spatial_two {r : ℝ} (hr : 0 < r) (x z : ℝ) :
    spatial 2 r x z = 2 * heatKernel (2*r) 0 *
      (1 - Real.exp (-((x-z)^2) / (4*r))) := by
  have hi (w : ℝ) := (memLp_two_heatKernel_sub hr w).integrable_sq
  have hc := (heatKernel_cross hr hr x z).1.const_mul 2
  unfold spatial difference
  simp only [Real.rpow_two, sq_abs]
  calc
    _ = ∫ y, heatKernel r (x-y)^2 - 2 * (heatKernel r (x-y) * heatKernel r (z-y)) +
        heatKernel r (z-y)^2 := by
      apply integral_congr_ae
      filter_upwards with y
      ring
    _ = _ := by
      have he := integral_add ((hi x).sub hc) (hi z)
      simp only [Pi.sub_apply] at he
      rw [he, integral_sub (hi x) hc, integral_const_mul,
        integral_sq_heatKernel_sub hr, integral_sq_heatKernel_sub hr,
        (heatKernel_cross hr hr x z).2, ← two_mul]
      simp only [heatKernel, ite_eq_left (show 0 < 2*r by positivity), sq, zero_mul, neg_zero,
        zero_div, Real.exp_zero, mul_one, show 2*(2*r) = 4*r by ring]
      ring

theorem spatial_two_bound {r : ℝ} (hr : 0 < r) (x z : ℝ) :
    spatial 2 r x z ≤ 2 * heatKernel (2*r) 0 * min 1 (|x-z|^2 / (4*r)) := by
  rw [spatial_two hr, sq_abs]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (heatKernel_nonneg _ _))
  refine le_min (sub_le_self _ (Real.exp_pos _).le) ?_
  rw [neg_div]
  linarith [Real.add_one_le_exp (-((x-z)^2 / (4*r)))]

open Set Real
def K := 2 / √(4 * π)
theorem K_pos : 0 < K := by unfold K; positivity

def slope (t d s : ℝ) := d^2 / (2 * √(t-s) * (d + √(t-s))^2)

theorem slope_integral {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    IntegrableOn (slope t d) (Ioo 0 t) ∧ (∫ s in Ioo 0 t, slope t d s) ≤ d := by
  let g := fun s : ℝ => d^2 / (d + √(t-s))
  have hc : Continuous g := by unfold g; fun_prop (disch := intro x; positivity)
  have hD (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt g (slope t d s) s := by
    have hr := sub_pos.mpr hs.2
    have h := ((hasDerivAt_id' s).const_sub t).sqrt hr.ne'
    convert (hasDerivAt_const s (d^2)).div (h.const_add d) (by positivity) using 1
    unfold slope
    field_simp
    ring
  have hi : IntervalIntegrable (slope t d) volume 0 t := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := g) hc.continuousOn
    · simpa only [min_eq_left ht.le, max_eq_right ht.le] using hD
    · intro s _
      unfold slope
      positivity
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hi, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hc.continuousOn hD hi]
  apply (sub_le_self _ (show 0 ≤ g 0 by unfold g; positivity)).trans
  simp [g, sq, hd.ne']

theorem simple_bound {r : ℝ} (hr : 0 < r) (x z : ℝ) :
    spatial 2 r x z ≤ K * (min 1 (|x-z|^2 / (4*r)) / √r) := by
  apply (spatial_two_bound hr x z).trans_eq
  rw [heatKernel, ite_eq_left (by positivity : 0 < 2*r),
    show 2 * π * (2*r) = (4*π)*r by ring, Real.sqrt_mul (by positivity)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  unfold K
  ring

theorem min_bounds {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    min 1 (d^2 / (4*r)) / √r ≤ d / r ∧
    min 1 (d^2 / (4*r)) / √r ≤ 8 * (d^2 / (2 * √r * (d + √r)^2)) := by
  have hu := Real.sqrt_pos.mpr hr
  generalize hv : √r = u at *
  have he : r = u^2 := by rw [← hv, Real.sq_sqrt hr.le]
  rw [he]
  rcases le_total d u with h|h
  · have hs := pow_le_pow_left₀ (show 0 ≤ d+u by positivity) (show d+u ≤ 2*u by linarith) 2
    constructor <;> apply le_trans (div_le_div_of_nonneg_right (min_le_right _ _) hu.le)
    · field_simp
      nlinarith
    · field_simp
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg d), sq_nonneg (d*u)]
  · have hs := pow_le_pow_left₀ (show 0 ≤ d+u by positivity) (show d+u ≤ 2*d by linarith) 2
    constructor <;> apply le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hu.le)
    · field_simp
      linarith
    · field_simp
      nlinarith


def weight (b s : ℝ) := 1 + s ^ (-b)
def endpointC (t b : ℝ) :=
  K / (t/2) * (∫ s in Ioo 0 t, weight b s) + weight b (t/2) * K * 8

theorem measurable_spatial (a x z : ℝ) : Measurable (fun r => spatial a r x z) := by
  have h (w : ℝ) : Measurable (fun p : ℝ × ℝ => heatKernel p.1 (w-p.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    fun_prop
  have h' := ((continuous_abs.measurable.comp ((h x).sub (h z))).pow_const a).stronglyMeasurable
  exact (h'.integral_prod_right' (ν := volume)).measurable

/-- The weighted endpoint of heat-translation. No restriction on the distance is needed. -/
theorem weighted_two {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hb' : b < 1) (x z : ℝ) :
    IntegrableOn (fun s => weight b s * spatial 2 (t-s) x z) (Ioo 0 t) ∧
    (∫ s in Ioo 0 t, weight b s * spatial 2 (t-s) x z) ≤ endpointC t b * |x-z| := by
  by_cases he : x = z
  · subst z
    simp [spatial, difference]
  let d := |x-z|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr he)
  have hk := K_pos
  have hw : IntegrableOn (weight b) (Ioo 0 t) :=
    (integrableOn_const (measure_Ioo_lt_top.ne)).add
      ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by linarith : -1 < -b))
  have hw' : 0 ≤ weight b (t/2) := by unfold weight; positivity
  have hs := slope_integral ht hd
  let U := fun s => K / (t/2) * d * weight b s + weight b (t/2) * K * 8 * slope t d s
  have hi : IntegrableOn U (Ioo 0 t) :=
    (hw.const_mul _).add (hs.1.const_mul _)
  have hbound (s : ℝ) (h : s ∈ Ioo 0 t) :
      |weight b s * spatial 2 (t-s) x z| ≤ U s := by
    have hr := sub_pos.mpr h.2
    have h0 := h.1
    have h1 : 0 ≤ weight b s := by unfold weight; positivity
    have h2 : 0 ≤ spatial 2 (t-s) x z := by
      unfold spatial
      apply integral_nonneg
      intro y
      positivity
    rw [abs_of_nonneg (mul_nonneg h1 h2)]
    apply (mul_le_mul_of_nonneg_left (simple_bound hr x z) h1).trans
    have hmin := min_bounds hr hd.le
    dsimp only [U]
    rcases le_total s (t/2) with ha|ha
    · apply le_add_of_le_of_nonneg _ (by unfold slope; positivity)
      have hdv := hmin.1.trans (div_le_div_of_nonneg_left hd.le (by positivity : 0 < t/2)
        (show t/2 ≤ t-s by linarith))
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdv hk.le) h1).trans_eq
        (by ring)
    · apply le_add_of_nonneg_of_le (by positivity)
      have hle : weight b s ≤ weight b (t/2) := by
        unfold weight
        exact add_le_add_right (Real.rpow_le_rpow_of_nonpos (by positivity) ha (by linarith)) _
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin.2 hk.le) h1).trans
      unfold slope
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
  have hm : Measurable (fun s => weight b s * spatial 2 (t-s) x z) := by
    exact (measurable_const.add (measurable_id.pow_const (-b))).mul
      ((measurable_spatial 2 x z).comp (measurable_const.sub measurable_id))
  have hi' : IntegrableOn (fun s => weight b s * spatial 2 (t-s) x z) (Ioo 0 t) := by
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h
    exact (Real.norm_eq_abs _).le.trans (hbound s h)
  refine ⟨hi', (setIntegral_mono_on hi' hi measurableSet_Ioo
    (fun s h => (le_abs_self _).trans (hbound s h))).trans ?_⟩
  unfold U endpointC
  rw [integral_add (hw.const_mul _) (hs.1.const_mul _), integral_const_mul,
    integral_const_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2
    (show 0 ≤ weight b (t/2) * K * 8 by positivity))).trans_eq
  change _ = _ * d
  ring

end Unified.Translation
