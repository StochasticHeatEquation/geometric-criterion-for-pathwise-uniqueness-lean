import Unified.Local19.ComplexKernel
import Unified.Local19.Envelope

/-! Separate complex discs of cert-kernel-proof, 25b7dffd.
The second coordinate stays real when the first varies, and conversely. -/

noncomputable section
open Metric

namespace Unified.Local19

def paramD (x β : ℂ) := (2-β) * x
def paramT (x β : ℂ) := paramD x β + β - 1

structure SafeParameters (x β : ℂ) : Prop where
  positive : 0 < (paramD x β).re
  reciprocal : 1 / 1.4 ≤ (paramD x β)⁻¹.re
  exponent : ‖paramT x β‖ ≤ 0.9

theorem inverse_margin {z : ℂ} {d r : ℝ} (hr : r < d) (hu : d+r ≤ 1.4)
    (hz : ‖z - d‖ < r) : 0 < z.re ∧ 1 / 1.4 ≤ z⁻¹.re := by
  have hx : |z.re - d| < r := by simpa using (Complex.abs_re_le_norm (z - d)).trans_lt hz
  have hp : 0 < z.re := by linarith [(abs_lt.mp hx).1]
  have hne : z ≠ 0 := fun h => by simp [h] at hp
  refine ⟨hp, ?_⟩
  have hs := pow_le_pow_left₀ (norm_nonneg _) hz.le 2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hs
  rw [Complex.inv_re, div_le_div_iff₀ (by norm_num) (Complex.normSq_pos.mpr hne),
    Complex.normSq_apply]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr.le)
    (show 0 ≤ d+r-z.re by linarith [(abs_lt.mp hx).2]), mul_le_mul_of_nonneg_left hu hp.le]

variable {x β : ℝ} {z : ℂ}

theorem paramT_real (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval) :
    ‖paramT x β‖ ≤ 1/3 := by
  have h : paramT x β = (((2-β)*x+β-1 : ℝ) : ℂ) := by simp [paramT,paramD]
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  exact (rectangle_bounds hx hy).2.2

theorem x_denominator_margin (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval)
    (hz : z ∈ ball (x : ℂ) 0.28) : 2/25 < (paramD z β).re := by
  change x ∈ Set.Icc (1/3) (1633/4000) at hx
  change β ∈ Set.Icc 0 (1/2) at hy
  have h : |z.re - x| < 0.28 := by
    simpa using (Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.mp hz)
  have h1 : 4/75 < z.re := by linarith [(abs_lt.mp h).1, hx.1]
  rw [paramD, show (2:ℂ)-β = ((2-β : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  nlinarith [hy.2, mul_nonneg (show 0 ≤ 1/2-β by linarith [hy.2])
    (show 0 ≤ z.re by linarith)]

theorem beta_denominator_margin (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval)
    (hz : z ∈ ball (β : ℂ) 0.8) : 7/30 < (paramD x z).re := by
  change x ∈ Set.Icc (1/3) (1633/4000) at hx
  change β ∈ Set.Icc 0 (1/2) at hy
  have h : |z.re - β| < 0.8 := by
    simpa using (Complex.abs_re_le_norm (z - β)).trans_lt (mem_ball_iff_norm.mp hz)
  have h1 : 0.7 < 2-z.re := by linarith [(abs_lt.mp h).2, hy.2]
  rw [paramD, mul_comm, Complex.re_ofReal_mul, Complex.sub_re, show (2:ℂ).re = 2 by norm_num]
  nlinarith [hx.1, mul_nonneg (sub_nonneg.mpr hx.1) (show 0 ≤ 2-z.re by linarith)]

/-- Strict denominator estimates in cert-envelope-proof, after cancelling
(1-β)c before continuation. -/
theorem disc_denominator {w : ℂ} {d r : ℝ} (hd : 0 < d) (hr : d+r ≤ 1.4)
    (hw : ‖w - d‖ < r) (hl : 2/25 < w.re) :
    ‖w‖ < 1.4 ∧ ‖w⁻¹‖ < 13 := by
  have h0 := hl.trans_le (Complex.re_le_norm w)
  constructor
  · have h := norm_sub_norm_le w (d : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd] at h
    linarith
  · rw [norm_inv, ← one_div, div_lt_iff₀ (by linarith : 0 < ‖w‖)]
    linarith

theorem envelope_x (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval)
    (hz : z ∈ ball (x : ℂ) 0.28) :
    SafeParameters z β ∧ (‖paramD z β‖ < 1.4 ∧ ‖(paramD z β)⁻¹‖ < 13) ∧
      ‖paramT z β‖ < 0.9 := by
  change x ∈ Set.Icc (1/3) (1633/4000) at hx
  change β ∈ Set.Icc 0 (1/2) at hy
  have h2 : 0 < 2-β := by linarith [hy.2]
  have hd : ‖paramD z β - (((2-β)*x : ℝ) : ℂ)‖ < (2-β)*0.28 := by
    rw [show paramD z β - (((2-β)*x : ℝ) : ℂ) =
      ((2-β : ℝ) : ℂ) * (z-x) by simp [paramD, mul_sub],
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
    exact mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hz) h2
  have h := inverse_margin (mul_lt_mul_of_pos_left (by linarith [hx.1] : 0.28 < x) h2)
    (by linarith [(rectangle_bounds hx hy).2.1, hy.1]) hd
  have hden := disc_denominator (rectangle_bounds hx hy).1
    (by linarith [(rectangle_bounds hx hy).2.1, hy.1]) hd
    (by linarith [x_denominator_margin hx hy hz] : 2/25 < (paramD z β).re)
  suffices ht : ‖paramT z β‖ < 0.9 from ⟨⟨h.1,h.2,ht.le⟩, hden, ht⟩
  rw [show paramT z β = paramT x β + (paramD z β - (((2-β)*x : ℝ) : ℂ)) by
    simp [paramD,paramT]; ring]
  refine (norm_add_le _ _).trans_lt ?_
  linarith [paramT_real hx hy,hy.1]

theorem envelope_beta (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval)
    (hz : z ∈ ball (β : ℂ) 0.8) :
    SafeParameters x z ∧ (‖paramD x z‖ < 1.4 ∧ ‖(paramD x z)⁻¹‖ < 13) ∧
      ‖paramT x z‖ < 0.9 := by
  change x ∈ Set.Icc (1/3) (1633/4000) at hx
  change β ∈ Set.Icc 0 (1/2) at hy
  have h0 : 0 < x := by linarith [hx.1]
  have h1 : 0 < 1-x := by linarith [hx.2]
  have hd : ‖paramD x z - (((2-β)*x : ℝ) : ℂ)‖ < 0.8*x := by
    rw [show paramD x z - (((2-β)*x : ℝ) : ℂ) = -(z-β)*x by
      simp [paramD]; ring, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact mul_lt_mul_of_pos_right (mem_ball_iff_norm.mp hz) h0
  have h := inverse_margin (mul_lt_mul_of_pos_right (by linarith [hy.2] : 0.8 < 2-β) h0)
    (by linarith [(rectangle_bounds hx hy).2.1, hx.2]) hd
  have hden := disc_denominator (rectangle_bounds hx hy).1
    (by linarith [(rectangle_bounds hx hy).2.1, hx.2]) hd
    (by linarith [beta_denominator_margin hx hy hz] : 2/25 < (paramD x z).re)
  suffices ht : ‖paramT x z‖ < 0.9 from ⟨⟨h.1,h.2,ht.le⟩, hden, ht⟩
  rw [show paramT x z = paramT x β + (z-β)*((1-x : ℝ) : ℂ) by simp [paramT,paramD]; ring]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
  linarith [paramT_real hx hy, mul_lt_mul_of_pos_right (mem_ball_iff_norm.mp hz) h1, hx.1]

theorem safe_x (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval)
    (hz : z ∈ ball (x : ℂ) 0.28) : SafeParameters z β :=
  (envelope_x hx hy hz).1

theorem safe_beta (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval)
    (hz : z ∈ ball (β : ℂ) 0.8) : SafeParameters x z :=
  (envelope_beta hx hy hz).1

end Unified.Local19
