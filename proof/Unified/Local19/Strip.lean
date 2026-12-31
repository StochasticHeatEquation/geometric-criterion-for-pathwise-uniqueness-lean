import Unified.Local19.Applications
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! 25b7dffd, cert-quadrature-proof and cert-tests. The 20 factors include
both endpoints of the degree-19 basis. The shift is in s, not v. -/

noncomputable section
open Finset Real
open Set (Icc)

namespace Unified.Local19

def shiftDen (v : ℝ) (z : ℂ) : ℂ := ((1 - v : ℝ) : ℂ) + v * Complex.exp z

def shiftC (v : ℝ) (i : Fin 20) (z : ℂ) : ℂ :=
  ((v : ℂ) * Complex.exp z) ^ i.val * ((1 - v : ℝ) : ℂ) ^ (19 - i.val) *
    (Nat.choose 19 i.val : ℂ) / shiftDen v z ^ 25

def shifted (v : ℝ) (i : Fin 20) (s : ℝ) : ℝ :=
  (v * exp s) ^ i.val * (1 - v) ^ (19 - i.val) * (Nat.choose 19 i.val : ℝ) /
    (1 - v + v * exp s) ^ 25

theorem shiftC_real (v : ℝ) (i : Fin 20) (s : ℝ) :
    shiftC v i s = (shifted v i s : ℂ) := by
  simp [shiftC, shifted, shiftDen]

/-- The multiplicative form evaluated in the table test. -/
theorem shifted_table (v : ℝ) (i : Fin 20) (s : ℝ) :
    shifted v i s =
      let H := (1 - v + v * exp s)⁻¹
      H ^ 6 * ((1 - v) * H) ^ (19 - i.val) * (v * exp s * H) ^ i.val *
        (Nat.choose 19 i.val : ℝ) := by
  let H := (1 - v + v * exp s)⁻¹
  have hpow : H ^ 25 = H ^ 6 * H ^ (19 - i.val) * H ^ i.val := by
    rw [← pow_add, ← pow_add, show 6 + (19 - i.val) + i.val = 25 by omega]
  dsimp only [shifted]
  rw [div_eq_mul_inv, ← inv_pow, hpow, mul_pow (1 - v), mul_pow (v * exp s)]
  unfold H
  ring

variable {v b : ℝ} {z : ℂ}

theorem shift_mass_pos (hv : v ∈ Set.Icc 0 1) (x : ℝ) :
    0 < 1 - v + v * exp x := by
  have hv0 := hv.1
  rcases hv.2.eq_or_lt with he | h
  · rw [he]; simp [exp_pos]
  have := sub_pos.mpr h
  positivity

/-- Rotate by half the negative phase and project onto the real axis. -/
theorem denominator_projection (hv : v ∈ Set.Icc 0 1) (hb : b < π) (hz : |z.im| ≤ b) :
    cos (b / 2) * (1 - v + v * exp z.re) ≤ ‖shiftDen v z‖ := by
  let w : ℂ := ⟨0, -(z.im / 2)⟩
  have hw : ‖Complex.exp w‖ = 1 := by rw [Complex.norm_exp]; exact exp_zero
  have hc : cos (b / 2) ≤ cos (z.im / 2) := by
    rw [← cos_abs (z.im / 2), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by linarith)
  have he : (shiftDen v z * Complex.exp w).re =
      cos (z.im / 2) * (1 - v + v * exp z.re) := by
    rw [shiftDen, add_mul, mul_assoc (v : ℂ), ← Complex.exp_add,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.exp_re, Complex.exp_re]
    simp only [w, Complex.add_re, Complex.add_im, add_zero, exp_zero, cos_neg,
      show z.im + -(z.im / 2) = z.im / 2 by ring]
    ring
  exact (mul_le_mul_of_nonneg_right hc (shift_mass_pos hv z.re).le).trans
    (he.symm.trans_le ((Complex.re_le_norm _).trans_eq (by rw [norm_mul, hw, mul_one])))

theorem shiftDen_ne (hv : v ∈ Set.Icc 0 1) (hz : |z.im| < π) : shiftDen v z ≠ 0 := by
  have hc : 0 < cos (|z.im| / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg z.im, pi_pos], by linarith⟩
  exact norm_pos_iff.mp ((mul_pos hc (shift_mass_pos hv _)).trans_le
    (denominator_projection hv hz le_rfl))

theorem shiftC_analytic (hv : v ∈ Set.Icc 0 1) (i : Fin 20) (hz : |z.im| < π) :
    AnalyticAt ℂ (shiftC v i) z := by
  have hden : AnalyticAt ℂ (shiftDen v) z :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_cexp)
  unfold shiftC
  exact (((analyticAt_const.mul analyticAt_cexp).pow i.val |>.mul
    (analyticAt_const.pow (19 - i.val))).mul analyticAt_const).div
    (hden.pow 25) (pow_ne_zero _ (shiftDen_ne hv hz))

theorem binomial_term_bound {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (i : Fin 20) :
    B ^ i.val * A ^ (19 - i.val) * (Nat.choose 19 i.val : ℝ) ≤ (A + B) ^ 19 := by
  rw [add_comm, add_pow]
  exact single_le_sum (f := fun k => B ^ k * A ^ (19 - k) * (Nat.choose 19 k : ℝ))
    (fun _ _ => by positivity) (mem_range.mpr i.isLt)

theorem shift_mass_inv (hv : v ∈ Set.Icc 0 1) (x : ℝ) :
    1 / (1 - v + v * exp x) ^ 6 ≤ max 1 (exp (-6 * x)) := by
  rcases le_total 0 x with hx | hx
  · have he : 1 ≤ exp x := one_le_exp_iff.mpr hx
    have h : 1 ≤ 1 - v + v * exp x := by nlinarith [hv.1]
    exact (div_le_one_of_le₀ (one_le_pow₀ h) (pow_nonneg (by linarith) _)).trans
      (le_max_left _ _)
  · have he : exp x ≤ 1 := exp_le_one_iff.mpr hx
    have h : exp x ≤ 1 - v + v * exp x := by nlinarith [hv.2]
    calc
      _ ≤ 1 / exp x ^ 6 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (exp_pos _).le h _)
      _ = exp (-6 * x) := by
        rw [neg_mul, exp_neg, exp_ofNat_mul, one_div]
      _ ≤ _ := le_max_right _ _

theorem shiftC_strip (hv : v ∈ Set.Icc 0 1) (i : Fin 20) (hb : b < π) (hz : |z.im| ≤ b) :
    ‖shiftC v i z‖ ≤ (1 / cos (b / 2) ^ 25) * max 1 (exp (-6 * z.re)) := by
  let m := 1 - v + v * exp z.re
  have hm : 0 < m := shift_mass_pos hv _
  have hc : 0 < cos (b / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg z.im, pi_pos], by linarith⟩
  have h1 := sub_nonneg.mpr hv.2
  have h2 := mul_nonneg hv.1 (exp_pos z.re).le
  unfold shiftC
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hv.1, Complex.norm_exp, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg h1, Complex.norm_natCast, norm_pow]
  calc
    _ ≤ m ^ 19 / (cos (b / 2) * m) ^ 25 := by
      exact div_le_div₀ (by positivity) (binomial_term_bound h1 h2 i)
        (by positivity) (pow_le_pow_left₀ (mul_pos hc hm).le (denominator_projection hv hb hz) _)
    _ = 1 / cos (b / 2) ^ 25 * (1 / m ^ 6) := by
      rw [mul_pow, show m ^ 25 = m ^ 19 * m ^ 6 by rw [← pow_add]]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (shift_mass_inv hv _) (by positivity)

end Unified.Local19
