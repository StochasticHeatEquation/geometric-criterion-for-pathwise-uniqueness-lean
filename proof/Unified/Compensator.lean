import Unified.Stable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Stable Laplace compensator by a positive second-order remainder and Fubini. -/
open Real MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace Unified.Stable

variable (a : Index) {c s : ℝ}

/-- The kernel used to recover the compensated exponential without separating
its three terms, which would not be separately integrable near zero. -/
def remainderKernel (c s z : ℝ) : ℝ := (c-s) * (z^2 * exp (-(s*z)))

theorem integral_remainderKernel (hc : 0 ≤ c) (z : ℝ) :
    (∫ s in Ioo 0 c, remainderKernel c s z) = exp (-(c*z)) - 1 + c*z := by
  let F (s : ℝ) := (1 - (c-s)*z) * exp (-(s*z))
  have hD (s : ℝ) (_ : s ∈ uIcc 0 c) :
      HasDerivAt F (remainderKernel c s z) s := by
    have h := (hasDerivAt_id' s)
    convert ((((h.const_sub c).mul_const z).const_sub 1).mul
      ((h.mul_const z).neg.exp)) using 1
    unfold remainderKernel
    simp only [Pi.neg_apply]
    ring
  have hi : Continuous (fun s => remainderKernel c s z) := by unfold remainderKernel; fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hi.intervalIntegrable _ _)]
  simp [F]
  ring

/-- Exponentially damped second moment, with the manuscript's exact coefficient. -/
theorem damped_square (hs : 0 < s) :
    (∫ z, z^2 * exp (-(s*z)) ∂marks a) = a.val * (a.val-1) * s^(a.val-2) := by
  rw [marks, integral_withDensity_eq_integral_toReal_smul
    (measurable_density a).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have ha := sub_pos.mpr a.property.2
  calc
    _ = ∫ z in Ioi (0 : ℝ), coefficient a * (z ^ (2 - a.val - 1) * exp (-(s*z))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      have hz' : 0 < z := hz
      dsimp only
      rw [ENNReal.toReal_ofReal (density_pos a hz').le, smul_eq_mul, density,
        show 2-a.val-1 = -1-a.val+2 by ring, Real.rpow_add hz', Real.rpow_two]
      ring
    _ = _ := by
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hs, one_div,
        Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_sub, coefficient]
      have hG := (Real.Gamma_pos_of_pos ha).ne'
      field_simp

theorem integral_remainderKernel_marks (c : ℝ) (hs : 0 < s) :
    (∫ z, remainderKernel c s z ∂marks a) = (c-s) * (a.val * (a.val-1) * s^(a.val-2)) := by
  unfold remainderKernel
  rw [integral_const_mul, damped_square a hs]

theorem integral_power_remainder (hc : 0 < c) :
    (∫ s in Ioo 0 c, (c-s) * (a.val * (a.val-1) * s^(a.val-2))) = c^a.val := by
  have ha := a.property.1
  have ha' : 0 < a.val := zero_lt_one.trans ha
  have ha₁ := sub_pos.mpr ha
  have h₁ : -1 < a.val-2 := by linarith
  have h₂ : -1 < a.val-1 := by linarith
  calc
    _ = ∫ s in Ioo 0 c, a.val * (a.val-1) * (c * s^(a.val-2) - s^(a.val-1)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      dsimp only
      rw [show a.val-1 = a.val-2+1 by ring, Real.rpow_add_one hs.1.ne']
      ring
    _ = _ := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hc.le,
        intervalIntegral.integral_sub ((intervalIntegral.intervalIntegrable_rpow' h₁).const_mul c)
          (intervalIntegral.intervalIntegrable_rpow' h₂),
        intervalIntegral.integral_const_mul, integral_rpow (.inl h₁), integral_rpow (.inl h₂),
        show a.val-2+1 = a.val-1 by ring, sub_add_cancel, Real.zero_rpow ha₁.ne',
        Real.zero_rpow ha'.ne', Real.rpow_sub_one hc.ne']
      field_simp
      ring

/-- Both the section and the integral of its norm are integrable. Each follows
from a strictly positive value of the corresponding Bochner integral. -/
theorem integrable_remainderKernel (hc : 0 < c) :
    Integrable (Function.uncurry (remainderKernel c))
      ((volume.restrict (Ioo 0 c)).prod (marks a)) := by
  have hm : Measurable (Function.uncurry (remainderKernel c)) := by
    unfold Function.uncurry remainderKernel
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply Integrable.of_integral_ne_zero
    change (∫ z, remainderKernel c s z ∂marks a) ≠ 0
    rw [integral_remainderKernel_marks a c hs.1]
    exact (mul_pos (sub_pos.mpr hs.2) (mul_pos (mul_pos (zero_lt_one.trans a.property.1)
      (sub_pos.mpr a.property.1)) (Real.rpow_pos_of_pos hs.1 _))).ne'
  · apply Integrable.of_integral_ne_zero
    refine ne_of_eq_of_ne ?_ (Real.rpow_pos_of_pos hc a.val).ne'
    rw [← integral_power_remainder a hc]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only [Function.uncurry]
    rw [← integral_remainderKernel_marks a c hs.1]
    apply integral_congr_ae
    filter_upwards with z
    exact Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.2.le)
      (mul_nonneg (sq_nonneg z) (Real.exp_pos _).le))

/-- Laplace compensator of the original positive mark intensity, including c = 0. -/
theorem laplace_compensator (hc : 0 ≤ c) :
    Integrable (fun z => exp (-(c*z)) - 1 + c*z) (marks a) ∧
    (∫ z, exp (-(c*z)) - 1 + c*z ∂marks a) = c^a.val := by
  rcases hc.eq_or_lt with h|h
  · subst c
    simp [Real.zero_rpow (zero_lt_one.trans a.property.1).ne']
  have hi := integrable_remainderKernel a h
  constructor
  · exact hi.integral_prod_right.congr (ae_of_all _ (integral_remainderKernel h.le))
  · calc
      _ = ∫ z, ∫ s in Ioo 0 c, remainderKernel c s z ∂volume ∂marks a :=
        integral_congr_ae (ae_of_all _ fun z => (integral_remainderKernel h.le z).symm)
      _ = ∫ s in Ioo 0 c, ∫ z, remainderKernel c s z ∂marks a :=
        (integral_integral_swap hi).symm
      _ = _ := by
        rw [← integral_power_remainder a h]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs =>
          integral_remainderKernel_marks a c hs.1

end Unified.Stable
