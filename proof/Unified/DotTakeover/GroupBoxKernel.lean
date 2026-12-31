import Unified.TimeWeight

/- The ordered pointwise estimate and the normalization calculation are
   the private steps from Unified.Spatial at 710c9d1. We retain the
   enlarged endpoint Gaussians up to the spatial integration. -/
open MeasureTheory SheTheorem Real Set
open scoped ENNReal
noncomputable section
namespace SHEClosed.Actual.BoxClock
private theorem gauss {u v d : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hd : v - u ≤ d) :
    |exp (-(u ^ 2) / 2) - exp (-(v ^ 2) / 2)| ≤
      2 * min 1 d * exp (-(u ^ 2) / 4) := by
  have h₀ := sub_nonneg.mpr hv
  have h₁ := pow_le_pow_left₀ hu hv 2
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
  have fac : exp (-(u ^ 2) / 2) - exp (-(v ^ 2) / 2) =
      (1 - exp ((u ^ 2 - v ^ 2) / 2)) * exp (-(u ^ 2) / 2) := by
    rw [sub_mul, one_mul, ← Real.exp_add]
    congr 2
    ring
  rw [fac, show -(u ^ 2) / 2 = -(u ^ 2) / 4 + -(u ^ 2) / 4 by ring,
    Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rcases le_total 1 d with h | h
  · rw [min_eq_left h]
    linarith [Real.exp_pos ((u^2 - v^2) / 2), Real.add_one_le_exp (u^2/4), sq_nonneg u]
  rw [min_eq_right h]
  calc
    _ ≤ (v ^ 2 - u ^ 2) / 2 := by linarith [Real.add_one_le_exp ((u^2 - v^2)/2)]
    _ = (v - u) * ((u + v)/2) := by ring
    _ ≤ d * (2 * exp (u ^ 2 / 4)) := by
      apply mul_le_mul hd _ (by linarith) (h₀.trans hd)
      nlinarith [Real.add_one_le_exp (u^2/4), sq_nonneg (u-1)]
    _ = _ := by ring

private theorem scaled (r x : ℝ) (hr : 0 < r) :
    heatKernel r x = (√(2 * π * r))⁻¹ * exp (-((|x| / √r) ^ 2) / 2) ∧
    heatKernel (2*r) x = (√(2 * π * r))⁻¹ / √2 * exp (-((|x| / √r) ^ 2) / 4) := by
  have h : √(2 * π * (2*r)) = √2 * √(2 * π * r) := by
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  simp only [heatKernel, ite_eq_left hr, ite_eq_left (by positivity : 0 < 2*r),
    div_pow, sq_abs, Real.sq_sqrt hr.le, h]
  constructor
  · congr 2
    ring
  · rw [mul_inv_rev, div_eq_mul_inv]
    congr 2
    ring

private theorem ordered {r x z : ℝ} (hr : 0 < r) (h : |x| ≤ |z|) :
    |heatKernel r x - heatKernel r z| ≤
    2 * √2 * min 1 (|x-z| / √r) * heatKernel (2*r) x := by
  have h₀ : 0 < √r := Real.sqrt_pos.mpr hr
  have hd : |z| / √r - |x| / √r ≤ |x-z| / √r := by
    rw [← sub_div, abs_sub_comm x z]
    exact div_le_div_of_nonneg_right (abs_sub_abs_le_abs_sub z x) h₀.le
  have g := gauss (by positivity) (div_le_div_of_nonneg_right h h₀.le) hd
  rw [(scaled r x hr).1, (scaled r z hr).1, (scaled r x hr).2, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < (√(2*π*r))⁻¹)]
  apply (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (√(2*π*r))⁻¹)).trans_eq
  field_simp

private theorem max_power {r : ℝ} (hr : 0 < r) (a : ℝ) :
    heatKernel (2*r) 0 ^ (a-1) = ((√(4 * π))⁻¹) ^ (a-1) * r ^ (-(a-1)/2) := by
  rw [heatKernel, ite_eq_left (show 0 < 2*r by positivity),
    show 2*π*(2*r) = 4*π*r by ring, Real.sqrt_mul (by positivity)]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, exp_zero, mul_one]
  rw [mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (Real.sqrt_nonneg r),
    Real.sqrt_eq_rpow r, ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le,
    show -(1/2*(a-1)) = -(a-1)/2 by ring]

private theorem power {r x z : ℝ} (hr : 0 < r) (h : |x| ≤ |z|) {a : ℝ} (ha : 1 ≤ a) :
    |heatKernel r x - heatKernel r z| ^ a ≤
      (2 * √2 * min 1 (|x-z| / √r)) ^ a *
      heatKernel (2*r) 0 ^ (a-1) * (heatKernel (2*r) x + heatKernel (2*r) z) := by
  have ht : 0 < 2*r := by positivity
  have hx := heatKernel_nonneg (2*r) x
  have hz := heatKernel_nonneg (2*r) z
  have hmax := heatKernel_nonneg (2*r) 0
  apply (Real.rpow_le_rpow (abs_nonneg _) (ordered hr h) (by linarith : 0 ≤ a)).trans
  rw [Real.mul_rpow (by positivity) hx, mul_assoc _ (heatKernel (2*r) 0 ^ (a-1))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = heatKernel (2*r) x ^ (a-1) * heatKernel (2*r) x := by
      rw [← Real.rpow_add_one (heatKernel_pos ht x).ne', sub_add_cancel]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hx (heatKernel_le_at_zero ht x) (sub_nonneg.mpr ha))
      (le_add_of_nonneg_right hz) hx (by positivity)


def wideCost (R : ℝ) := √2 * exp (R^2/32)
theorem wideCost_pos (R : ℝ) : 0 < wideCost R := by unfold wideCost; positivity

theorem heat_widen {r R x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : |x| ≤ R) (y : ℝ) :
    heatKernel (2*r) (x-y) * exp (y^2/64) ≤ wideCost R * heatKernel (4*r) (x-y) := by
  have hx' : x^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have he : -(x-y)^2 / (2*(2*r)) + y^2/64 ≤ R^2/32 + (-(x-y)^2)/(2*(4*r)) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') hr.le,
      mul_nonneg (sq_nonneg (2*x-y)) hr.le,
      mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 4-r by linarith)]
  have h := Real.exp_le_exp.mpr he
  rw [Real.exp_add,Real.exp_add] at h
  rw [heatKernel,ite_eq_left (by positivity : 0 < 2*r),heatKernel,
    ite_eq_left (by positivity : 0 < 4*r),mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (√(2*π*(2*r)))⁻¹)).trans_eq ?_
  have hs : √(2*π*(4*r)) = √2 * √(2*π*(2*r)) := by
    rw [← Real.sqrt_mul (by positivity)]
    ring_nf
  rw [hs,wideCost]
  field_simp

theorem diff_point {r x z : ℝ} (hr : 0 < r) (y : ℝ) :
    |heatKernel r (x-y) - heatKernel r (z-y)| ≤
      2 * √2 * min 1 (|x-z| / √r) *
      (heatKernel (2*r) (x-y) + heatKernel (2*r) (z-y)) := by
  have hm : 0 ≤ 2 * √2 * min 1 (|x-z| / √r) := by positivity
  rcases le_total |x-y| |z-y| with h|h
  · have hh := ordered hr h
    rw [sub_sub_sub_cancel_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (heatKernel_nonneg _ _)) hm)
  · have hh := ordered hr h
    rw [sub_sub_sub_cancel_right,abs_sub_comm z x,abs_sub_comm (heatKernel _ _)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (heatKernel_nonneg _ _)) hm)

open Unified.Translation
theorem spatial_wide {a r R x z : ℝ} (ha : 1 ≤ a) (hr : 0 < r) (hr' : r ≤ 1)
    (hx : |x| ≤ R) (hz : |z| ≤ R) :
    (∫⁻ y : ℝ, ENNReal.ofReal (|difference r x z y|^a) * ENNReal.ofReal (exp (y^2/64))) ≤
      ENNReal.ofReal (wideCost R * Unified.Spatial.C a * r ^ (-(a-1)/2) *
        (min 1 (|x-z| / √r)) ^ a) := by
  let B := (2 * √2 * min 1 (|x-z| / √r)) ^ a * heatKernel (2*r) 0 ^ (a-1)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Real.rpow_nonneg (heatKernel_nonneg _ _) _)
  let f := fun y => |heatKernel r (x-y) - heatKernel r (z-y)| ^ a
  let g := fun y => B * (heatKernel (2*r) (x-y) + heatKernel (2*r) (z-y))
  have bound (y : ℝ) : f y ≤ g y := by
    rcases le_total |x-y| |z-y| with h | h
    · simpa only [f, g, B, sub_sub_sub_cancel_right] using power hr h ha
    · rw [show f y = |heatKernel r (z-y) - heatKernel r (x-y)| ^ a by
        unfold f; rw [abs_sub_comm]]
      simpa only [g, B, sub_sub_sub_cancel_right, abs_sub_comm z x,
        add_comm (heatKernel (2*r) (z-y))] using power hr h ha
  let V := fun y => B * (wideCost R * (heatKernel (4*r) (x-y) + heatKernel (4*r) (z-y)))
  have ht : 0 < 4*r := by positivity
  have hv (y : ℝ) : 0 ≤ V y := mul_nonneg hB (mul_nonneg (wideCost_pos R).le
    (add_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)))
  have hi := integrable_heatKernel_sub ht x
  have hj := integrable_heatKernel_sub ht z
  have hi' : Integrable V := ((hi.add hj).const_mul (wideCost R)).const_mul B
  have he : (∫ y, V y) = wideCost R * Unified.Spatial.C a * r ^ (-(a-1)/2) *
      (min 1 (|x-z| / √r)) ^ a := by
    unfold V
    rw [integral_const_mul,integral_const_mul,integral_add hi hj,integral_heatKernel_sub ht,
      integral_heatKernel_sub ht]
    unfold B Unified.Spatial.C
    rw [max_power hr, Real.mul_rpow (by positivity) (by positivity)]
    ring
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hv)]
  apply lintegral_mono
  intro y
  change ENNReal.ofReal (f y) * ENNReal.ofReal (exp (y^2/64)) ≤ ENNReal.ofReal (V y)
  rw [← ENNReal.ofReal_mul (show 0 ≤ f y by unfold f; positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (bound y) (exp_pos _).le).trans ?_
  unfold g V
  rw [mul_assoc,add_mul,mul_add (wideCost R)]
  exact mul_le_mul_of_nonneg_left (add_le_add (heat_widen hr hr' hx y) (heat_widen hr hr' hz y)) hB

end SHEClosed.Actual.BoxClock
#print axioms SHEClosed.Actual.BoxClock.spatial_wide
#print axioms SHEClosed.Actual.BoxClock.diff_point
