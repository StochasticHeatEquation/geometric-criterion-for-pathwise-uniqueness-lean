import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Unified.BetaInversion
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

noncomputable def betaKernel (a b y : ℝ) := y ^ (a - 1) * (1-y) ^ (b-1)

theorem betaKernel_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (betaKernel a b) (Ioo 0 1) := by
  have hi := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa) (by simpa)
  have hi' : IntegrableOn (fun y : ℝ => ((y : ℂ) ^ ((a : ℂ)-1) * (1-(y : ℂ)) ^ ((b : ℂ)-1)).re) (Ioc 0 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hi
    exact hi.re
  apply (hi'.mono_set Ioo_subset_Ioc_self).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  change ((y : ℂ) ^ ((a : ℂ)-1) * (1-(y : ℂ)) ^ ((b : ℂ)-1)).re = betaKernel a b y
  unfold betaKernel
  norm_cast
  rw [← Complex.ofReal_cpow hy.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hy.2.le)]
  simp

theorem betaKernel_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y in Ioo 0 1, betaKernel a b y = Real.Gamma a * Real.Gamma b / Real.Gamma (a+b) := by
  rw [← ProbabilityTheory.beta, ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
    Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← integral_Ioc_eq_integral_Ioo, ← RCLike.re_to_complex, ← integral_re]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    unfold betaKernel
    change y ^ (a-1) * (1-y) ^ (b-1) = ((y : ℂ) ^ ((a : ℂ)-1) * (1-(y : ℂ)) ^ ((b : ℂ)-1)).re
    norm_cast
    rw [← Complex.ofReal_cpow hy.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hy.2)]
    simp
  · have hi := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa) (by simpa)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hi

theorem betaKernel_nonneg (a b : ℝ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    0 ≤ betaKernel a b y := mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _)

end Unified.BetaInversion
