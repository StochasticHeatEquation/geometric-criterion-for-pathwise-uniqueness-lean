import Unified.Local20.WeightedKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
The lag integral in weighted-noise-kernel-proof.tex at 25b7dffd.
The change of variables r = v + u² is applied to both integrability
and the integral. Multiplication by |z| gives a second change of
variables, with no exceptional case at z = 0.
-/

open MeasureTheory Set Real SheTheorem
noncomputable section
namespace Unified.Local20

def lag (v z r : ℝ) := heatKernel (2*(r-v)) 0 * exp (-((r-v)*z^2)/16)

private def bell (x : ℝ) := exp (-(1/16 : ℝ) * x^2)

private theorem bell_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (z : ℝ) :
    (∫ u in Ioc 0 b, bell (|z| * u)) * (1+|z|) ≤ 1 + √(π / (1/16)) := by
  have h₁ : (∫ u in Ioc 0 b, bell (|z| * u)) ≤ 1 := by
    have hc : Continuous (fun u => bell (|z| * u)) := by unfold bell; fun_prop
    have hi : IntegrableOn (fun u => bell (|z| * u)) (Ioc 0 b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (hc.intervalIntegrable 0 b)
    calc
      _ ≤ ∫ _u in Ioc (0:ℝ) b, (1:ℝ) := integral_mono hi (integrableOn_const measure_Ioc_lt_top.ne) (fun u =>
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
              (sq_nonneg _)))
      _ = b := by rw [← intervalIntegral.integral_of_le hb]; simp
      _ ≤ 1 := hb'
  have h₂ : (∫ u in Ioc 0 b, bell (|z| * u)) * |z| ≤ √(π / (1/16)) := by
    have changeVar := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := 0) (b := b) (f := fun u => |z| * u) (f' := fun _ => |z|) (g := bell)
      (by fun_prop) (fun u _ => by simpa using (hasDerivAt_id' u).const_mul |z|)
      (fun _ _ => abs_nonneg z)
    simp only [Function.comp_apply, mul_zero, intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_of_le (mul_nonneg (abs_nonneg z) hb)] at changeVar
    rw [← integral_mul_const, changeVar, ← integral_gaussian]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq (by norm_num))
      (ae_of_all _ fun x => (Real.exp_pos _).le)
  rw [mul_add, mul_one]
  exact add_le_add h₁ h₂

private theorem lag_mul_deriv (v z : ℝ) {u : ℝ} (hu : 0 < u) :
    lag v z (v+u^2) * (2*u) = (√π)⁻¹ * bell (|z| * u) := by
  have hn : √(2 * π * (2 * u^2)) = √π * (2*u) := by
    rw [show 2 * π * (2 * u^2) = π * (2*u)^2 by ring, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq (by positivity)]
  unfold lag bell
  rw [add_sub_cancel_left, heatKernel, ite_eq_left (by positivity), hn, mul_pow, sq_abs]
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [show -(u^2*z^2)/16 = -(1/16 : ℝ) * (z^2*u^2) by ring]
  field_simp

def lagConstant : ℝ := (√π)⁻¹ * (1 + √(π / (1/16)))

theorem lagConstant_pos : 0 < lagConstant := by unfold lagConstant; positivity

theorem lag_bound {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (z : ℝ) :
    IntegrableOn (lag v z) (Ioc v 1) ∧
    (∫ r in Ioc v 1, lag v z r) ≤ lagConstant / (1 + |z|) := by
  let b := √(1-v)
  let f := fun u : ℝ => v + u^2
  let d := fun u : ℝ => 2*u
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb' : b ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h₀ : f 0 = v := by simp [f]
  have h₁ : f b = 1 := by unfold f b; rw [Real.sq_sqrt (by linarith)]; ring
  have hf : ContinuousOn f (uIcc 0 b) := by unfold f; fun_prop
  have hd (u : ℝ) (_ : u ∈ Ioo (min 0 b) (max 0 b)) : HasDerivAt f (d u) u := by
    simpa [f,d] using (hasDerivAt_pow 2 u).const_add v
  have hpos (u : ℝ) (hu : u ∈ Ioo (min 0 b) (max 0 b)) : 0 ≤ d u := by
    rw [min_eq_left hb, max_eq_right hb] at hu
    exact mul_nonneg (by norm_num) hu.1.le
  let g := fun u => (√π)⁻¹ * bell (|z| * u)
  have hc : Continuous g := by unfold g bell; fun_prop
  have he : (fun u => (lag v z ∘ f) u * d u) =ᵐ[volume.restrict (Ioc 0 b)] g :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hu => lag_mul_deriv v z hu.1
  have hi : IntervalIntegrable (fun u => (lag v z ∘ f) u * d u) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (hc.intervalIntegrable 0 b)).congr he.symm
  have hI := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := lag v z) hf hd hpos).mp hi
  have hE := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := lag v z) hf hd hpos
  rw [h₀, h₁, intervalIntegrable_iff_integrableOn_Ioc_of_le hv'] at hI
  rw [h₀, h₁, intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hv',
    integral_congr_ae he] at hE
  refine ⟨hI, ?_⟩
  rw [← hE, le_div_iff₀ (by positivity)]
  unfold g lagConstant
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (bell_bound hb hb' z) (by positivity)

end Unified.Local20

#print axioms Unified.Local20.lag_bound
