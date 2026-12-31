import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Twice integrating a positive Laplace transform. No finite second
moment is imposed at zero. For the truncation we only need A'(1). -/

open MeasureTheory Real Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Unified.Laplace30

def psi (r z : ℝ) := exp (-(r * z)) - 1 + r * z
def slope (r z : ℝ) := z * (1 - exp (-(r * z)))
def curvature (r z : ℝ) := z ^ 2 * exp (-(r * z))

theorem psi_nonneg (r z : ℝ) : 0 ≤ psi r z := by
  unfold psi
  linarith [Real.add_one_le_exp (-(r * z))]

theorem slope_nonneg {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) : 0 ≤ slope r z :=
  mul_nonneg hz (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hr hz))))

theorem truncation_bound {z : ℝ} (hz : 0 ≤ z) :
    min (z ^ 2) z ≤ 2 * slope 1 z := by
  have ha : (z + 1) * exp (-z) ≤ 1 := by
    calc
      _ ≤ exp z * exp (-z) := mul_le_mul_of_nonneg_right
        (Real.add_one_le_exp z) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hb := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  unfold slope
  rw [one_mul]
  rcases le_total z 1 with h | h
  · have hsmall : z ≤ 2 * (1 - exp (-z)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb)]
    exact (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hsmall hz])
  · have hlarge : 1 ≤ 2 * (1 - exp (-z)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos (-z)).le]
    exact (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hlarge hz])

theorem ofReal_primitive {g d : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hc : ContinuousOn g (Icc 0 r)) (h0 : g 0 = 0)
    (hd : ∀ s, 0 < s → HasDerivAt g (d s) s)
    (hp : ∀ s, 0 < s → 0 ≤ d s) :
    (∫⁻ s in Ioc 0 r, ENNReal.ofReal (d s)) = ENNReal.ofReal (g r) := by
  have di : ∀ s ∈ Ioo 0 r, HasDerivAt g (d s) s := fun s hs => hd s hs.1
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc di (fun s hs => hp s hs.1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc di
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).2 hi)
  rw [intervalIntegral.integral_of_le hr, h0, sub_zero] at he
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] d := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with s hs
    exact hp s hs.1
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, he]

theorem integrate_curvature {z r : ℝ} (hz : 0 < z) (hr : 0 ≤ r) :
    (∫⁻ s in Ioc 0 r, ENNReal.ofReal (curvature s z)) = ENNReal.ofReal (slope r z) := by
  refine ofReal_primitive (g := fun s => slope s z) (d := fun s => curvature s z)
    hr (by unfold slope; fun_prop) (by simp [slope]) ?_
    (by intro s _; unfold curvature; positivity)
  intro s _
  have h := (((hasDerivAt_id' s).mul_const z).neg.exp.const_sub 1).const_mul z
  convert h using 1
  · rfl
  simp only [curvature, Pi.neg_apply]
  ring

theorem integrate_slope {z r : ℝ} (hz : 0 < z) (hr : 0 ≤ r) :
    (∫⁻ s in Ioc 0 r, ENNReal.ofReal (slope s z)) = ENNReal.ofReal (psi r z) := by
  refine ofReal_primitive (g := fun s => psi s z) (d := fun s => slope s z)
    hr (by unfold psi; fun_prop) (by simp [psi]) ?_
    (fun _ hs => slope_nonneg hs.le hz.le)
  intro s _
  have h := (hasDerivAt_id' s).mul_const z
  convert (h.neg.exp.sub_const 1).add h using 1
  · rfl
  simp only [slope, Pi.neg_apply]
  ring

theorem integrate_transform {κ : Measure ℝ} [SFinite κ]
    (hs : ∀ᵐ z ∂κ, 0 < z)
    {g d : ℝ → ℝ} {f F : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry f))
    (hf : ∀ z : ℝ, 0 < z → ∀ r, 0 ≤ r →
      (∫⁻ s in Ioc 0 r, ENNReal.ofReal (f s z)) = ENNReal.ofReal (F r z))
    (hd : ∀ s, 0 < s → HasDerivAt g (d s) s)
    (hp : ∀ s, 0 < s → 0 ≤ d s)
    (h : ∀ s, 0 < s → (∫⁻ z, ENNReal.ofReal (f s z) ∂κ) = ENNReal.ofReal (d s))
    (h0 : g 0 = 0) {r : ℝ} (hr : 0 ≤ r) (hc : ContinuousOn g (Icc 0 r)) :
    (∫⁻ z, ENNReal.ofReal (F r z) ∂κ) = ENNReal.ofReal (g r) := by
  calc
    _ = ∫⁻ z, ∫⁻ s in Ioc 0 r, ENNReal.ofReal (f s z) ∂volume ∂κ := by
      apply lintegral_congr_ae
      filter_upwards [hs] with z hz using (hf z hz r hr).symm
    _ = ∫⁻ s in Ioc 0 r, ∫⁻ z, ENNReal.ofReal (f s z) ∂κ := by
      symm
      apply lintegral_lintegral_swap
      exact hm.ennreal_ofReal.aemeasurable
    _ = ∫⁻ s in Ioc 0 r, ENNReal.ofReal (d s) := by
      apply lintegral_congr_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with s hx using h s hx.1
    _ = _ := ofReal_primitive hr hc h0 hd hp

theorem integrable_truncation {κ : Measure ℝ} (hs : ∀ᵐ z ∂κ, 0 < z)
    {u : ℝ} (h : (∫⁻ z, ENNReal.ofReal (slope 1 z) ∂κ) = ENNReal.ofReal u) :
    Integrable (fun z : ℝ => min (z ^ 2) z) κ := by
  have hslope : Integrable (slope 1) κ := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (show Measurable (slope 1) by unfold slope; fun_prop).aestronglyMeasurable
      (hs.mono fun z hz => slope_nonneg zero_le_one hz.le)).mp ?_
    rw [h]
    exact ENNReal.ofReal_ne_top
  refine (hslope.const_mul 2).mono' (by fun_prop) ?_
  filter_upwards [hs] with z hz
  rw [Real.norm_of_nonneg (le_min (sq_nonneg _) hz.le)]
  exact truncation_bound hz.le

theorem toReal_transform {κ : Measure ℝ} {f : ℝ → ℝ} {u : ℝ}
    (hm : Measurable f) (hn : 0 ≤ᵐ[κ] f) (hu : 0 ≤ u)
    (h : (∫⁻ z, ENNReal.ofReal (f z) ∂κ) = ENNReal.ofReal u) :
    Integrable f κ ∧ (∫ z, f z ∂κ) = u := by
  constructor
  · refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp ?_
    rw [h]
    exact ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable, h,
      ENNReal.toReal_ofReal hu]

end Unified.Laplace30
