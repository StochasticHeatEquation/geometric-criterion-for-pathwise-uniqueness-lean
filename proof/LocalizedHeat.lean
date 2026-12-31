import Mathlib
import SheTheorem.HeatKernel
open MeasureTheory SheTheorem Real
noncomputable section
namespace Localized
def heat (μ : Measure ℝ) (t x : ℝ) := ∫ y, heatKernel t (x-y) ∂μ

lemma kernel_cmp {s t x y M : ℝ} (hs : 0 < s) (hst : 2*s ≤ t)
    (hd : (x-y)^2 ≤ M*t) (z : ℝ) :
    heatKernel s (x-z) ≤ (√(t/s) * exp M) * heatKernel t (y-z) := by
  have ht : 0 < t := by linarith
  have h : -((x-z)^2)/(2*s) ≤ M + -((y-z)^2)/(2*t) := by
    have a : (y-z)^2 ≤ 2*(x-z)^2 + 2*(x-y)^2 := by nlinarith [sq_nonneg (x-z+(x-y))]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left a hs.le,mul_le_mul_of_nonneg_left hd hs.le,
      mul_le_mul_of_nonneg_right hst (sq_nonneg (x-z))]
  have eq : (√(2*π*s))⁻¹ = √(t/s) * (√(2*π*t))⁻¹ := by
    rw [sqrt_div ht.le,sqrt_mul (by positivity : 0 ≤ 2*π),sqrt_mul (by positivity : 0 ≤ 2*π)]
    field_simp
  rw [heatKernel,ite_eq_left hs,heatKernel,ite_eq_left ht,eq]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity :
    0 ≤ √(t/s) * (√(2*π*t))⁻¹)).trans_eq ?_
  rw [exp_add]
  ring

lemma intK (μ : Measure ℝ) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Integrable (fun z => heatKernel s (x-z)) μ := by
  refine (integrable_const (μ:=μ) (heatKernel s 0)).mono_nonneg ?_
    (.of_forall fun z => heatKernel_nonneg _ _) (.of_forall fun z => heatKernel_le_at_zero hs _)
  apply Measurable.aestronglyMeasurable
  simp only [heatKernel,ite_eq_left hs]
  fun_prop

theorem transfer (μ : Measure ℝ) [IsFiniteMeasure μ] {A D u k x y M C : ℝ}
    (hu : 0 < u) (ha : 0 < A) (hd : 2*A ≤ D)
    (hxy : (x-y)^2 ≤ M*(D*u)) (h : heat μ (D*u) y ≤ C*(D*u)^k) :
    heat μ (A*u) x ≤ (√(D/A) * exp M * C * D^k) * u^k := by
  have hp : 0 < D := by linarith
  have hs : 0 < A*u := by positivity
  have ht : 0 < D*u := by positivity
  have rel : 2*(A*u) ≤ D*u := by nlinarith
  have hc := integral_mono (intK μ hs x)
    ((intK μ ht y).const_mul (√(D*u/(A*u)) * exp M)) (kernel_cmp hs rel hxy)
  rw [integral_const_mul, mul_div_mul_right _ _ hu.ne'] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ √(D/A) * exp M)).trans_eq ?_)
  rw [Real.mul_rpow hp.le hu.le]
  ring

#print axioms transfer
end Localized
