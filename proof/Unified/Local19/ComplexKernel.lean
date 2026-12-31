import Unified.Local19.Kernel
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Complex extension of the actual kernel in the right half-plane.
The estimates use the principal logarithm only in the disc |w-1|<1.
Source 25b7dffd, cert-quadrature-proof and cert-data. -/

noncomputable section
open Real Metric

namespace Unified.Local19

def decay (d : ℝ) (z : ℂ) : ℂ := Complex.exp (z * ((-1/d : ℝ) : ℂ))

def kernelC (d t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.log (1 - decay d z)) - 1

variable {d t x β a M : ℝ} {z : ℂ}

theorem rectangle_bounds (hx : x ∈ Set.Icc (1/3) (1633/4000))
    (hβ : β ∈ Set.Icc 0 (1/2)) :
    0 < (2-β)*x ∧ (2-β)*x ≤ 0.817 ∧ |(2-β)*x + β - 1| ≤ 1/3 := by
  have h1 : 0 < 2-β := by linarith [hβ.2]
  have hl := mul_le_mul_of_nonneg_left hx.1 h1.le
  have hu := mul_le_mul_of_nonneg_left hx.2 h1.le
  exact ⟨mul_pos h1 (by linarith [hx.1]), by linarith [hβ.1],
    abs_le.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩⟩

theorem norm_decay (d : ℝ) (z : ℂ) : ‖decay d z‖ = exp (-(z.re / d)) := by
  rw [decay, Complex.norm_exp, mul_comm z, Complex.re_ofReal_mul]
  congr 1
  ring

theorem kernelC_real (hd : 0 < (2-β)*x) {s : ℝ} (hs : 0 < s) :
    kernelC ((2-β)*x) ((2-β)*x+β-1) s = (kernel0 x β s : ℂ) := by
  have h : 0 ≤ 1 - exp (s * (-1 / ((2-β)*x))) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hs.le (div_nonpos_of_nonpos_of_nonneg
        (by norm_num) hd.le)))
  simp only [kernelC, kernel0, decay, Complex.ofReal_sub, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_log h]

theorem kernelC_analytic (hd : 0 < d) (hz : 0 < z.re) (t : ℝ) :
    AnalyticAt ℂ (kernelC d t) z := by
  have hn : ‖decay d z‖ < 1 := by
    rw [norm_decay, exp_lt_one_iff]
    exact neg_neg_of_pos (div_pos hz hd)
  have hp : 1 - decay d z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (decay d z)])
  have he : AnalyticAt ℂ (decay d) z := (analyticAt_id.mul analyticAt_const).cexp
  have hw : AnalyticAt ℂ (fun w => 1 - decay d w) z := analyticAt_const.sub he
  exact (analyticAt_const.mul (hw.clog hp)).cexp.sub analyticAt_const

theorem decay_half (hd : 0 < d) (hd1 : d ≤ 0.817) (hz : 3 / 5 ≤ z.re) :
    ‖decay d z‖ ≤ 1/2 := by
  rw [norm_decay, exp_neg, ← one_div]
  have h : 0.734 ≤ z.re / d := (le_div_iff₀ hd).mpr (by linarith)
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by norm_num) ((quadratic_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 0.734)).trans (exp_le_exp.mpr h))

theorem kernelC_far (ht : |t| ≤ 1/3) (hu : ‖decay d z‖ ≤ 1/2) :
    ‖kernelC d t z‖ ≤ ‖decay d z‖ := by
  have hl := Complex.norm_log_one_add_half_le_self
    (z := -decay d z) (by rw [norm_neg]; exact hu)
  rw [norm_neg, ← sub_eq_add_neg] at hl
  have hn : ‖(t : ℂ) * Complex.log (1 - decay d z)‖ ≤ 1/3 * (3/2 * ‖decay d z‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ht hl (norm_nonneg _) (by norm_num)
  exact (Complex.norm_exp_sub_one_le (by linarith : ‖(t : ℂ) *
    Complex.log (1 - decay d z)‖ ≤ 1)).trans (by linarith)

theorem decay_gap (hd : 0 < d) (hd1 : d ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hz : a/8 ≤ z.re) : a/9 ≤ ‖1 - decay d z‖ := by
  have h : a/8 ≤ z.re / d := (le_div_iff₀ hd).mpr (by nlinarith)
  have hu : ‖decay d z‖ ≤ 1 - a/9 := by
    rw [norm_decay, exp_neg, ← one_div]
    refine (one_div_le_one_div_of_le (by linarith : 0 < a/8 + 1)
      ((add_le_add h le_rfl).trans (add_one_le_exp _))).trans ?_
    exact (div_le_iff₀ (by linarith : 0 < a/8 + 1)).mpr (by nlinarith)
  exact le_trans (by rw [norm_one]; linarith) (norm_sub_norm_le 1 (decay d z))

theorem kernelC_near (hd : 0 < d) (hd1 : d ≤ 1) (ht : |t| ≤ 1/3)
    (ha : 0 < a) (ha1 : a ≤ 1) (hz : a/8 ≤ z.re) (hm : 1 ≤ M)
    (hma : 1 ≤ M ^ 3 * a) : ‖kernelC d t z‖ ≤ 4 * M := by
  let w := 1 - decay d z
  have hl : a/9 ≤ ‖w‖ := decay_gap hd hd1 ha ha1 hz
  have hp : 0 < ‖w‖ := by linarith
  have hu : ‖w‖ ≤ 2 := by
    have h : ‖decay d z‖ ≤ 1 := by
      rw [norm_decay, exp_le_one_iff]
      exact neg_nonpos.mpr (div_nonneg (by linarith) hd.le)
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have he : ‖Complex.exp ((t : ℂ) * Complex.log w)‖ ≤ 3 * M := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re]
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by linarith)
    rw [← exp_ofNat_mul]
    have hm3 : 1 ≤ M ^ 3 := one_le_pow₀ hm
    rcases le_total 0 (log ‖w‖) with h | h
    · calc
        _ ≤ exp (log ‖w‖) := exp_le_exp.mpr (by nlinarith [(abs_le.mp ht).2])
        _ ≤ _ := by rw [exp_log hp, mul_pow]; linarith
    · calc
        _ ≤ exp (-(log ‖w‖)) := exp_le_exp.mpr (by nlinarith [(abs_le.mp ht).1])
        _ ≤ _ := by
          rw [exp_neg, exp_log hp, ← one_div, div_le_iff₀ hp, mul_pow]
          nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ M ^ 3)]
  exact (norm_sub_le (Complex.exp ((t : ℂ) * Complex.log w)) 1).trans
    (by rw [norm_one]; linarith)

end Unified.Local19
