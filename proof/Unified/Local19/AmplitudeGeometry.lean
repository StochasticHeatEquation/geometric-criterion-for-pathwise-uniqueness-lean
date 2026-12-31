import Unified.Local19.Physical
import Unified.Local19.Panels

/-! Actual two radius regimes of amplitude-panel-error-proof, 25b7dffd.
The ratio estimate uses the real part of 1 + (exp s - 1) z. -/

noncomputable section
open Metric Real

namespace Unified.Local19

structure AmpRegion (z : ℂ) (K : ℝ) : Prop where
  positive : 0 ≤ z.re
  slope : ‖z‖ ≤ K * z.re
  base : ‖1-z‖ + ‖z‖ ≤ K

variable {z : ℂ} {u l K s : ℝ}

theorem tangent_small (hu : 0 < u) (h : ‖z-u‖ < 2*u/3) :
    0 ≤ z.re ∧ ‖z‖ ≤ 27/20 * z.re := by
  have h1 : |z.re-u| < 2*u/3 := by
    simpa using (Complex.abs_re_le_norm (z-u)).trans_lt h
  have hp : 0 ≤ z.re := by linarith [(abs_lt.mp h1).1]
  have ht := pow_le_pow_left₀ (norm_nonneg _) h.le 2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero] at ht
  refine ⟨hp, le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_⟩
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (5*u-9*z.re), sq_nonneg z.re]

theorem amp_lower (hl : 0 < l) (hu : l ≤ u) (hh : u ≤ 1/2)
    (hz : z ∈ ball (u : ℂ) (2*l/3)) : AmpRegion z (27/20) := by
  have hd := mem_ball_iff_norm.mp hz
  obtain ⟨hp,hs⟩ := tangent_small (hl.trans_le hu) (hd.trans_le (by linarith : 2*l/3 ≤ 2*u/3))
  have hc : ‖1-z-((1-u:ℝ):ℂ)‖ < 2*(1-u)/3 := by
    rw [show 1-z-((1-u:ℝ):ℂ) = -(z-u) by push_cast; ring, norm_neg]
    linarith
  have hb := (tangent_small (by linarith : 0 < 1-u) hc).2
  rw [Complex.sub_re, Complex.one_re] at hb
  exact ⟨hp, hs, by linarith⟩

theorem amp_upper (hu : 1/2 ≤ u) (hh : u ≤ 1)
    (hz : z ∈ ball (u : ℂ) (3/20)) : AmpRegion z (13/10) := by
  have h := mem_ball_iff_norm.mp hz
  have hr : |z.re-u| < 3/20 := by
    simpa using (Complex.abs_re_le_norm (z-u)).trans_lt h
  have hp : 0.35 ≤ z.re := by linarith [(abs_lt.mp hr).1]
  have hi : |z.im| < 3/20 := by
    simpa using (Complex.abs_im_le_norm (z-u)).trans_lt h
  refine ⟨by linarith, ?_, ?_⟩
  · refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by linarith) ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hi.le 2
    rw [sq_abs] at hs
    nlinarith [pow_le_pow_left₀ (by norm_num) hp 2]
  · have h1 := norm_sub_norm_le z (u : ℂ)
    have h2 := norm_sub_norm_le (1-z) ((1-u:ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ u)] at h1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1-u),
      show 1-z-((1-u:ℝ):ℂ) = -(z-u) by push_cast; ring, norm_neg] at h2
    linarith

def ampDen (z : ℂ) (s : ℝ) := 1 - z + z * (exp s : ℂ)

theorem AmpRegion.ratio (hz : AmpRegion z K) (hs : 0 < s) :
    1 ≤ ‖ampDen z s‖ ∧ ‖z * (exp s : ℂ)‖ + ‖1-z‖ ≤ K * ‖ampDen z s‖ := by
  have he := one_le_exp_iff.mpr hs.le
  have hk : 0 ≤ K := le_trans (by positivity) hz.base
  have hh := Complex.re_le_norm (ampDen z s)
  rw [show (ampDen z s).re = 1 - z.re + exp s * z.re by
    rw [ampDen, mul_comm z, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.re_ofReal_mul]] at hh
  refine ⟨by nlinarith [hz.positive], ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  linarith [hz.base, mul_le_mul_of_nonneg_left hh hk,
    mul_le_mul_of_nonneg_right hz.slope (sub_nonneg.mpr he)]

theorem AmpRegion.den_ne (hz : AmpRegion z K) (hs : 0 < s) : ampDen z s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hz.ratio hs).1)

theorem amp_panel (r : Fin 55) :
    (0 < (positivePanel r).lo ∧ (positivePanel r).width ≤ (positivePanel r).lo / 2 ∧
      ∀ u ∈ (positivePanel r).interval, ∀ z ∈ ball (u:ℂ) (2*(positivePanel r).lo/3),
        AmpRegion z (27/20)) ∨
    ((positivePanel r).width ≤ 1/10 ∧
      ∀ u ∈ (positivePanel r).interval, ∀ z ∈ ball (u:ℂ) (3/20), AmpRegion z (13/10)) := by
  have hm := (strictMono_nat_of_lt_succ edge_step).monotone
  have hp : 0 < edge r.val := lt_of_lt_of_le (by rw [edge_initial]; positivity)
    (hm (Nat.zero_le r.val))
  by_cases h : r.val < 50
  · have he := edge_rule h
    have h1 := he.trans_le (min_le_left _ _)
    have h2 := he.trans_le (min_le_right _ _)
    left
    refine ⟨hp, ?_, fun u hu z hz => amp_lower hp hu.1 (hu.2.trans h2) hz⟩
    change edge (r.val+1) - edge r.val ≤ edge r.val/2
    linarith
  · have h1 : 1/2 ≤ edge r.val := le_trans (by norm_num [edge]) (hm (show 50 ≤ r.val by omega))
    have h2 := (hm (show r.val+1 ≤ 55 by omega)).trans_eq edge_final
    right
    refine ⟨?_, fun u hu z hz => amp_upper (h1.trans hu.1) (hu.2.trans h2) hz⟩
    change edge (r.val+1) - edge r.val ≤ 1/10
    rw [edge_tenth (by omega : 50 ≤ r.val)]
    linarith

end Unified.Local19
