import Unified.Theory04.Strip
import Unified.Local19.StripBounds

/- The analytic-strip estimate also holds after contraction against
   a bounded Bernstein vector, with no factor counting the columns. -/
noncomputable section
open Finset Real
namespace SHEUnified.R1
open Unified.Local19
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem same_shift (v : ℝ) (i : Fin 20) :
    Unified.Theory04.shifted i.val v = shiftC v i := by
  rw [Unified.Theory04.shifted_eq (show i.val ≤ 19 by omega)]
  funext z
  unfold Unified.Theory04.factor Unified.Theory04.den shiftC shiftDen
  ring

/-- The individual estimate on the open strip and each closed substrip,
    with the real restriction used by the quadrature code. -/
theorem shift_strip {v : ℝ} (hv : v ∈ Set.Icc 0 1) (i : Fin 20) :
    AnalyticOnNhd ℂ (shiftC v i) {z : ℂ | |z.im| < π} ∧
    (∀ s : ℝ, shiftC v i s = (shifted v i s : ℂ)) ∧
    ∀ b : ℝ, 0 ≤ b → b < π → ∀ z : ℂ, |z.im| ≤ b →
      0 < cos (b/2) * (1-v+v*exp z.re) ∧
      cos (b/2) * (1-v+v*exp z.re) ≤ ‖shiftDen v z‖ ∧
      ‖shiftC v i z‖ ≤ (cos (b/2))⁻¹ ^ 25 * max 1 (exp (-6*z.re)) := by
  have h := Unified.Theory04.strip (show i.val ≤ 19 by omega) hv
  rw [same_shift v i] at h
  exact ⟨h.1, shiftC_real v i, h.2⟩

/-- The sum of the absolute values has a single binomial numerator. -/
theorem shift_norm_sum {v : ℝ} (hv : v ∈ Set.Icc 0 1) (z : ℂ) :
    (∑ i : Fin 20, ‖shiftC v i z‖) =
    (1-v+v*exp z.re)^19 / ‖shiftDen v z‖ ^ 25 := by
  have he (i : Fin 20) :
      ‖shiftC v i z‖ = (v*exp z.re)^i.val * (1-v)^(19-i.val) *
        (Nat.choose 19 i.val : ℝ) / ‖shiftDen v z‖ ^ 25 := by
    unfold shiftC
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hv.1, Complex.norm_exp, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hv.2), Complex.norm_natCast, norm_pow]
  simp_rw [he]
  rw [← sum_div, Fin.sum_univ_eq_sum_range (fun i =>
    (v*exp z.re)^i * (1-v)^(19-i) * (Nat.choose 19 i : ℝ)), ← add_pow,
    add_comm (v * exp z.re)]

theorem shift_contraction_strip (c : Fin 20 → ℝ) {M v b : ℝ} {z : ℂ}
    (hc : ∀ i, |c i| ≤ M) (hv : v ∈ Set.Icc 0 1) (hb : b < π) (hz : |z.im| ≤ b) :
    ‖∑ i, (c i : ℂ) * shiftC v i z‖ ≤
      M * ((cos (b/2))⁻¹ ^ 25 * max 1 (exp (-6*z.re))) := by
  have hM := (abs_nonneg _).trans (hc 0)
  let m := 1-v+v*exp z.re
  have hm : 0 < m := shift_mass_pos hv _
  have ha : 0 ≤ b := (abs_nonneg _).trans hz
  have hd := (shift_strip hv 0).2.2 b ha hb z hz
  have hcos : 0 < cos (b/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  calc
    _ ≤ ∑ i : Fin 20, M * ‖shiftC v i z‖ := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
    _ = M * (m^19 / ‖shiftDen v z‖ ^ 25) := by rw [← mul_sum, shift_norm_sum hv]
    _ ≤ M * (m^19 / (cos (b/2)*m)^25) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ hd.1.le hd.2.1 25)) hM
    _ = M * ((cos (b/2))⁻¹ ^ 25 * (1 / m^6)) := by
      rw [mul_pow, show m ^ 25 = m ^ 19 * m ^ 6 by rw [← pow_add]]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (shift_mass_inv hv _) (by positivity)) hM

end SHEUnified.R1
end
