import SheTheorem.HeatKernel
import Mathlib.Tactic.Linarith

/-!
Pointwise part of the upper hit bound in spectral.tex (25b7dffd).
The truncation argument in zoom-boundary-hits-proof.tex (f286a45f,
candidates.diff) motivates the choice of radius. No probabilistic
comparison or density regularity is assumed here.
-/
noncomputable section
open SheTheorem

namespace Unified.Local18

def radius (Z : ℝ) : ℝ := 32 * Real.sqrt (Real.log (1 + Z))

theorem radius_nonneg (Z : ℝ) : 0 ≤ radius Z := by
  unfold radius
  positivity

theorem radius_sq {Z : ℝ} (hz : 0 ≤ Z) :
    radius Z ^ 2 = 1024 * Real.log (1 + Z) := by
  rw [radius, mul_pow, Real.sq_sqrt (Real.log_nonneg (by linarith))]
  ring

/-- The exponential penalty can be used at either lag 1 or 4. -/
theorem penalized_kernel {t d : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 4) (y : ℝ)
    (hd : d ≤ (31 / 256) * y ^ 2) :
    heatKernel t y * Real.exp d ≤ Real.sqrt 128 * heatKernel 128 y := by
  have pt : 0 < t := by linarith
  have hnorm : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤
      Real.sqrt 128 * (Real.sqrt (2 * Real.pi * 128))⁻¹ := by
    rw [Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity) 128,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (le_mul_of_one_le_right (by positivity) ht))
  have hexp : -(y ^ 2) / (2 * t) + d ≤ -(y ^ 2) / (2 * 128) := by
    have hu : -(y ^ 2) / (2 * t) ≤ -(y ^ 2) / (2 * 4) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg y)]
    linarith only [hu, hd]
  rw [heatKernel, ite_eq_left pt, heatKernel, ite_eq_left (show (0 : ℝ) < 128 by norm_num),
    mul_assoc, ← Real.exp_add, ← mul_assoc (Real.sqrt 128)]
  exact mul_le_mul hnorm (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)

theorem narrow_kernel {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 4) (y : ℝ) :
    heatKernel t y ≤ Real.sqrt 128 * heatKernel 128 y := by
  simpa using penalized_kernel (d := 0) ht ht' y (by positivity)

/-- The 44 powers pay for Y ≤ (1+Z)^32 and leave twelve powers of decay. -/
theorem outside_kernel {t Z y : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 4)
    (hz : 0 ≤ Z) (hy : radius Z ≤ |y|) :
    heatKernel t y * (1 + Z) ^ 44 ≤ Real.sqrt 128 * heatKernel 128 y := by
  have h := pow_le_pow_left₀ (radius_nonneg Z) hy 2
  rw [radius_sq hz, sq_abs] at h
  have hd : (44 : ℝ) * Real.log (1 + Z) ≤ 31 / 256 * y ^ 2 := by
    linarith only [h, Real.log_nonneg (show 1 ≤ 1 + Z by linarith)]
  have he : Real.exp (44 * Real.log (1 + Z)) = (1 + Z) ^ 44 := by
    rw [show (44 : ℝ) = ((44 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log (by positivity)]
  exact he ▸ penalized_kernel ht ht' y hd

theorem outside_ratio {Z y : ℝ} (hz : 0 ≤ Z) (hy : radius Z < |y|) :
    heatKernel 4 y / heatKernel 128 y ≤ Real.sqrt 128 / (1 + Z) ^ 44 := by
  rw [div_le_div_iff₀ (heatKernel_pos (by norm_num) _) (by positivity)]
  exact outside_kernel (by norm_num) le_rfl hz hy.le

/-- On the retained interval the wide kernel controls unweighted mass. -/
theorem inside_wide {Z y : ℝ} (hz : 0 ≤ Z) (hy : |y| ≤ radius Z) :
    heatKernel 128 0 ≤ (1 + Z) ^ 4 * heatKernel 128 y := by
  have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs, radius_sq hz] at h
  have he : Real.exp (4 * Real.log (1 + Z)) = (1 + Z) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log (by positivity)]
  rw [← he, heatKernel, heatKernel, ite_eq_left (show (0 : ℝ) < 128 by norm_num),
    ite_eq_left (show (0 : ℝ) < 128 by norm_num), mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) (by positivity)

/-- Direct heat kernel division, uniformly up to both endpoints. -/
theorem inside_shift {R x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ R) :
    Real.exp (-2 * R - 2) * heatKernel 1 y ≤ heatKernel 1 (x - y) := by
  have hxy : -(2 * R) ≤ x * y := by
    have b := mul_le_mul hx hy (abs_nonneg y) (by norm_num)
    rw [← abs_mul] at b
    exact (abs_le.mp b).1
  have xx := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at xx
  simp only [heatKernel, ite_eq_left zero_lt_one]
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [xx, hxy]))
    (by positivity)

/-- An explicit uniform large-Z threshold, independent of the initial measure. -/
def threshold : ℝ := max 24 (Real.exp 16641)

theorem threshold_le {Z : ℝ} (hz : threshold ≤ Z) : 24 ≤ Z :=
  (le_max_left _ _).trans hz

theorem shift_cost {Z : ℝ} (hz : threshold ≤ Z) :
    Real.exp (2 * radius Z + 2) ≤ Real.sqrt (1 + Z) := by
  have hp : 0 < 1 + Z := by linarith [threshold_le hz]
  have hl : 16641 ≤ Real.log (1 + Z) := by
    rw [Real.le_log_iff_exp_le hp]
    exact (le_max_right _ _).trans (hz.trans (by linarith))
  have ha : 129 ≤ Real.sqrt (Real.log (1 + Z)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  apply Real.le_sqrt_of_sq_le
  rw [sq, ← Real.exp_add, ← Real.le_log_iff_exp_le hp]
  unfold radius
  nlinarith only [ha, Real.sq_sqrt (show 0 ≤ Real.log (1 + Z) by linarith),
    sq_nonneg (Real.sqrt (Real.log (1 + Z)) - 129)]

theorem shift_lower {Z : ℝ} (hz : threshold ≤ Z) :
    Real.sqrt Z / 4 ≤ Real.exp (-2 * radius Z - 2) * (Z / 2) := by
  have pz : 0 ≤ Z := by linarith [threshold_le hz]
  have h : Real.exp (2 * radius Z + 2) ≤ 2 * Real.sqrt Z := by
    refine (shift_cost hz).trans ?_
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt pz]
    exact ⟨by positivity, by linarith [threshold_le hz]⟩
  rw [show -2 * radius Z - 2 = -(2 * radius Z + 2) by ring, Real.exp_neg,
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.sqrt Z / 4)).trans_eq ?_
  nlinarith only [Real.sq_sqrt pz]

end Unified.Local18
