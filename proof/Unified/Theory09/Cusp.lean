import Unified.Theory09.Approximation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Real
noncomputable section
namespace Unified.Theory09

def leftPart (l : ℝ) (φ : ℝ → ℝ) (x : ℝ) :=
  exp (-(l*x)) * ∫ y in Iio x, exp (l*y) * φ y

def rightPart (l : ℝ) (φ : ℝ → ℝ) (x : ℝ) :=
  exp (l*x) * ∫ y in Ici x, exp (-(l*y)) * φ y

def smoothCusp (l : ℝ) (φ : ℝ → ℝ) (x : ℝ) :=
  ∫ y, exp (-l*|x-y|) * φ y

def slope (l : ℝ) (φ : ℝ → ℝ) (x : ℝ) :=
  l*(rightPart l φ x - leftPart l φ x)

variable {φ : ℝ → ℝ} (l : ℝ) (hc : Continuous φ) (hk : HasCompactSupport φ)
include hc hk

theorem split_cusp (x : ℝ) :
    smoothCusp l φ x = leftPart l φ x + rightPart l φ x := by
  have hi : Integrable (fun y => exp (-l*|x-y|) * φ y) volume :=
    (show Continuous (fun y => exp (-l*|x-y|) * φ y) by fun_prop).integrable_of_hasCompactSupport
      (hk.mul_left (f := fun y => exp (-l*|x-y|)))
  unfold smoothCusp leftPart rightPart
  rw [← intervalIntegral.integral_Iio_add_Ici (b := x) hi.integrableOn hi.integrableOn,
    ← integral_const_mul,← integral_const_mul]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Iio
    intro y hy
    change y < x at hy
    dsimp only
    rw [abs_of_pos (sub_pos.mpr hy), ← mul_assoc, ← exp_add]
    ring_nf
  · apply setIntegral_congr_fun measurableSet_Ici
    intro y hy
    change x ≤ y at hy
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hy), ← mul_assoc, ← exp_add]
    ring_nf

theorem left_deriv (x : ℝ) :
    HasDerivAt (leftPart l φ) (φ x - l*leftPart l φ x) x := by
  let f := fun y => exp (l*y) * φ y
  have h : Continuous f := by unfold f; fun_prop
  have hi : Integrable f volume := h.integrable_of_hasCompactSupport
    (hk.mul_left (f := fun y => exp (l*y)))
  have hd : HasDerivAt (fun r => ∫ y in Iio r, f y) (f x) x := by
    have ht := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
    convert ht.add_const (∫ y in Iio 0, f y) using 1
    funext r
    rw [← intervalIntegral.integral_Iio_sub_Iio' hi.integrableOn hi.integrableOn,sub_add_cancel]
  have he : HasDerivAt (fun r => exp (-(l*r))) (exp (-(l*x)) * (-l)) x := by
    simpa using (((hasDerivAt_id' x).const_mul l).neg.exp)
  convert he.mul hd using 1 <;> try rfl
  unfold leftPart f
  rw [← mul_assoc (exp (-(l*x))) (exp (l*x)), ← exp_add, neg_add_cancel,exp_zero]
  ring

theorem right_deriv (x : ℝ) :
    HasDerivAt (rightPart l φ) (l*rightPart l φ x - φ x) x := by
  let f := fun y => exp (-(l*y)) * φ y
  have h : Continuous f := by unfold f; fun_prop
  have hi : Integrable f volume := h.integrable_of_hasCompactSupport
    (hk.mul_left (f := fun y => exp (-(l*y))))
  have hd : HasDerivAt (fun r => ∫ y in Ici r, f y) (-(f x)) x := by
    have ht := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
    convert ht.const_sub (∫ y in Ici 0, f y) using 1
    funext r
    rw [← intervalIntegral.integral_Ici_sub_Ici' hi.integrableOn hi.integrableOn,sub_sub_cancel]
  have he : HasDerivAt (fun r => exp (l*r)) (exp (l*x) * l) x := by
    simpa using ((hasDerivAt_id' x).const_mul l).exp
  convert he.mul hd using 1 <;> try rfl
  unfold rightPart f
  rw [mul_neg,← mul_assoc (exp (l*x)) (exp (-(l*x))), ← exp_add,add_neg_cancel,exp_zero]
  ring

theorem cusp_deriv (x : ℝ) : HasDerivAt (smoothCusp l φ) (slope l φ x) x := by
  rw [funext (split_cusp l hc hk)]
  have h := (left_deriv l hc hk x).add (right_deriv l hc hk x)
  rw [show slope l φ x = φ x - l*leftPart l φ x + (l*rightPart l φ x - φ x) by
    unfold slope; ring]
  exact h

theorem cusp_second (x : ℝ) : HasDerivAt (slope l φ)
    (l^2*smoothCusp l φ x - 2*l*φ x) x := by
  have h := ((right_deriv l hc hk x).sub (left_deriv l hc hk x)).const_mul l
  rw [split_cusp l hc hk, show l^2*(leftPart l φ x + rightPart l φ x) - 2*l*φ x =
    l*((l*rightPart l φ x - φ x) - (φ x - l*leftPart l φ x)) by ring]
  exact h

theorem cusp_unit (hl : 0 ≤ l) (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) (x : ℝ) :
    |smoothCusp l φ x| ≤ 1 := by
  rw [smoothCusp,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (hc.integrable_of_hasCompactSupport hk) ?_).trans_eq hi)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (hn _))]
  exact mul_le_of_le_one_left (hn y) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (abs_nonneg _)))

theorem cusp_tensors (hl : 0 ≤ l) (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) :
    ∃ F : ℕ → ℝ → ℝ → ℝ, (∀ n, SmoothSum (F n)) ∧
      (∀ n x y, |F n x y| ≤ 1) ∧ ∀ x y,
        Filter.Tendsto (fun n => F n x y) Filter.atTop (nhds (smoothCusp l φ (x-y))) := by
  have hf : Continuous (smoothCusp l φ) := continuous_iff_continuousAt.mpr fun x =>
    (cusp_deriv l hc hk x).continuousAt
  exact tensor_sequence (cusp_deriv l hc hk) (cusp_second l hc hk)
    (by fun_prop) (cusp_unit l hc hk hl hn hi)

#print axioms cusp_second
#print axioms cusp_tensors
end Unified.Theory09
