import Unified.Local19.Integrand
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Both omitted integrals of cert-quadrature-proof (25b7dffd).
The estimate near zero uses the real cube bound, and the estimate at
infinity uses the principal logarithm estimate proved on the half-plane. -/

noncomputable section
open Real Set MeasureTheory

namespace Unified.Local19

variable {v x β s : ℝ}

theorem shifted_le_one (hv : v ∈ Icc 0 1) (i : Fin 20) (hs : 0 ≤ s) :
    |shifted v i s| ≤ 1 := by
  have h := shiftC_strip (z := s) hv i Real.pi_pos (by simp)
  rw [shiftC_real, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re,
    max_eq_left (exp_le_one_iff.mpr (by linarith))] at h
  simpa using h

theorem kernel_near_zero (hx : x ∈ Icc (1/3) (1633/4000)) (hβ : β ∈ Icc 0 (1/2))
    (hs : 0 < s) (hs1 : s ≤ 1) : |kernel0 x β s| ≤ 4/3 * s ^ (-1/3 : ℝ) := by
  have h := kernel_cube hx hβ hs hs1 le_rfl
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [mul_pow, ← rpow_mul_natCast hs.le,
    show (-1/3 : ℝ) * (↑(3 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one, ← div_eq_mul_inv]
  exact (le_div_iff₀ hs).mpr (h.trans (by norm_num))

theorem kernel_at_infinity (hx : x ∈ Icc (1/3) (1633/4000)) (hβ : β ∈ Icc 0 (1/2))
    (hs : 1 ≤ s) : |kernel0 x β s| ≤ exp (-s) := by
  obtain ⟨hd, hd1, ht⟩ := rectangle_bounds hx hβ
  have hu := decay_half (z := s) hd hd1 (by rw [Complex.ofReal_re]; linarith)
  have h := kernelC_far ht hu
  rw [kernelC_real hd (by linarith), Complex.norm_real, Real.norm_eq_abs, norm_decay,
    Complex.ofReal_re] at h
  exact h.trans (exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ hd).mpr (by nlinarith))))

def cutoff : ℝ := (1/2 : ℝ) ^ 90

theorem cutoff_power : cutoff ^ ((-1/3 : ℝ) + 1) = 1/2 ^ 60 := by
  unfold cutoff
  rw [← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1/2),
    show (↑(90 : ℕ) : ℝ) * (-1/3 + 1) = (↑(60 : ℕ) : ℝ) by norm_num,
    rpow_natCast, one_div, inv_pow, one_div]

theorem small_tail (hx : x ∈ Icc (1/3) (1633/4000)) (hβ : β ∈ Icc 0 (1/2))
    (hv : v ∈ Icc 0 1) (i : Fin 20) :
    |∫ s in Ioc 0 cutoff, integrand x β v i s| ≤ 1/2 ^ 59 := by
  have hcut : 0 ≤ cutoff := by unfold cutoff; positivity
  have hcut1 : cutoff ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hg : IntegrableOn (fun s : ℝ => 4/3 * s ^ (-1/3 : ℝ)) (Ioc 0 cutoff) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := cutoff)
      (by norm_num : (-1 : ℝ) < -1/3)).1).const_mul _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [integrand, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (shifted_le_one hv i hs.1.le)).trans
      (kernel_near_zero hx hβ hs.1 (hs.2.trans hcut1))
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le hcut,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1/3)),
      cutoff_power, Real.zero_rpow (by norm_num : (-1/3 : ℝ) + 1 ≠ 0)]
    norm_num

theorem large_tail (hx : x ∈ Icc (1/3) (1633/4000)) (hβ : β ∈ Icc 0 (1/2))
    (hv : v ∈ Icc 0 1) (i : Fin 20) :
    |∫ s in Ioi (38 : ℝ), integrand x β v i s| ≤ exp (-38) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrableOn_exp_neg_Ioi 38) ?_).trans_eq
    (integral_exp_neg_Ioi 38)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 38 < s at hs
  rw [integrand, Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (shifted_le_one hv i (by linarith))).trans
    (kernel_at_infinity hx hβ (by linarith))

end Unified.Local19
