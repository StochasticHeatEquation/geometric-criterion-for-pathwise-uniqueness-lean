import Unified.Damp

/-! One-step bounds for the damped correction. No regularity of the initial
measures beyond finiteness is required. -/

noncomputable section
open MeasureTheory SheTheorem Set
namespace Unified.Absorption

variable {C t M r : ℝ} {μ ν : FiniteMeasure ℝ} {b d : ℝ → ℝ → ℝ}

/-- Integrate the derivative of exp(-C(t-r))(A + M r). -/
theorem damp_affine_integral (C A M : ℝ) (ht : 0 < t) :
    (∫ r in Ioo 0 t, Real.exp (-C*(t-r)) * (C * (A + M*r) + M)) =
      A + M*t - Real.exp (-C*t) * A := by
  have hd (r : ℝ) : HasDerivAt (fun u ↦ Real.exp (-C*(t-u)) * (A + M*u))
      (Real.exp (-C*(t-r)) * (C * (A + M*r) + M)) r := by
    convert (((((hasDerivAt_id' r).const_sub t).const_mul (-C)).exp).mul
      (((hasDerivAt_id' r).const_mul M).const_add A)) using 1
    ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem smoothed_compare (hb : Strip b) (hd : Strip d)
    (hle : ∀ y, d r y - b r y ≤ C * (HeatStart.evolve ν r y - HeatStart.evolve μ r y))
    (hr : r ∈ Ioo 0 t) (x : ℝ) :
    smoothed d t x r - smoothed b t x r ≤
      C * (HeatStart.evolve ν t x - HeatStart.evolve μ t x) := by
  have hp := sub_pos.mpr hr.2
  have hi (m : FiniteMeasure ℝ) :
      Integrable (fun y ↦ heatKernel (t-r) (x-y) * HeatStart.evolve m r y) :=
    (HeatStart.integrable m hr.1).bdd_mul
      ((continuous_heatKernel hp).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
        exact heatKernel_le_at_zero hp _)
  have hu : Integrable (fun y ↦ heatKernel (t-r) (x-y) * HeatStart.evolve ν r y -
      heatKernel (t-r) (x-y) * HeatStart.evolve μ r y) := (hi ν).sub (hi μ)
  unfold smoothed
  rw [← integral_sub (hd.space t x r hr) (hb.space t x r hr)]
  refine (integral_mono ((hd.space t x r hr).sub (hb.space t x r hr))
    (hu.const_mul C) ?_).trans_eq ?_
  · intro y
    simp only [Pi.sub_apply, ← mul_sub]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hle y) (heatKernel_nonneg _ _)
  · rw [integral_const_mul, integral_sub (hi ν) (hi μ), HeatStart.semigroup ν hp hr.1,
      HeatStart.semigroup μ hp hr.1, sub_add_cancel]

theorem damp_compare (hC : 0 < C) (hm : μ.toMeasure ≤ ν.toMeasure)
    (hb : Strip b) (hd : Strip d)
    (hle : ∀ r, 0 < r → ∀ y, d r y - b r y ≤
      C * (HeatStart.evolve ν r y - HeatStart.evolve μ r y)) (ht : 0 < t) (x : ℝ) :
    damp C d t x - damp C b t x ≤ HeatStart.evolve ν t x - HeatStart.evolve μ t x := by
  let A := HeatStart.evolve ν t x - HeatStart.evolve μ t x
  have hA : 0 ≤ A := sub_nonneg.mpr (HeatStart.mono μ hm ht x)
  have hi : IntegrableOn (fun r ↦ Real.exp (-C*(t-r)) * (C * A)) (Ioo 0 t) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  unfold damp
  rw [← integral_sub (hd.weighted hC.le t x) (hb.weighted hC.le t x)]
  refine (integral_mono_ae (Integrable.sub (hd.weighted hC.le t x) (hb.weighted hC.le t x))
    hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp only [Pi.sub_apply, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (smoothed_compare hb hd (hle r hr.1) hr x)
      (Real.exp_pos _).le
  · have he := damp_affine_integral C A 0 ht
    simp only [zero_mul, add_zero] at he
    exact he.trans_le (sub_le_self _ (mul_nonneg (Real.exp_pos _).le hA))

theorem damp_linear (hC : 0 < C) (hb : Strip b)
    (hle : ∀ r, 0 < r → ∀ y, b r y ≤ C * (M*r) + M) (ht : 0 < t) (x : ℝ) :
    damp C b t x ≤ M*t := by
  have hi : IntegrableOn (fun r ↦ Real.exp (-C*(t-r)) * (C * (M*r) + M)) (Ioo 0 t) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  refine (integral_mono_ae (hb.weighted hC.le t x) hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hp := sub_pos.mpr hr.2
    refine (integral_mono (hb.space t x r hr)
      ((integrable_heatKernel_sub hp x).mul_const (C * (M*r) + M))
      (fun y ↦ mul_le_mul_of_nonneg_left (hle r hr.1 y) (heatKernel_nonneg _ _))).trans_eq ?_
    rw [integral_mul_const, integral_heatKernel_sub hp, one_mul]
  · simpa using damp_affine_integral C 0 M ht

end Unified.Absorption
