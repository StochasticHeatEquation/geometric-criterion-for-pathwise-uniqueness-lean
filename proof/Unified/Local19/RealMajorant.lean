import Unified.Local19.ParameterKernel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Real majorants for cert-kernel, 25b7dffd. Bernoulli's inequality
gives (1-r)^(-1/3)-1 ≤ r ((1-r)^(-1/3)-2/3). The same estimate
also works after multiplication by exp s, by separating the tail. -/

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace Unified.Local19

def realDecay (s : ℝ) := exp ((-1000/817) * s)
def realBound (s : ℝ) := realDecay s * (1 - realDecay s) ^ (-1/3 : ℝ)
def realPrimitive (s : ℝ) := 1.2255 * (1 - realDecay s) ^ (2/3 : ℝ)

variable {s x β : ℝ}

theorem realDecay_lt (hs : 0 < s) : realDecay s < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) hs)

theorem realBound_mass : IntegrableOn realBound (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0:ℝ), realBound s) = 1.2255 := by
  have h0 : Continuous realPrimitive := by
    have h : Continuous (fun s => 1 - realDecay s) := by unfold realDecay; fun_prop
    exact continuous_const.mul (h.rpow_const (fun _ => Or.inr (by norm_num)))
  have h1 (s : ℝ) (hs : s ∈ Set.Ioi (0:ℝ)) : HasDerivAt realPrimitive (realBound s) s := by
    have hd : HasDerivAt realDecay (realDecay s * (-1000/817)) s := by
      simpa only [realDecay, mul_one] using!
        ((hasDerivAt_id' s).const_mul (-1000/817)).exp
    have hp := ((hd.const_sub 1).rpow_const (p := (2/3:ℝ))
      (Or.inl (sub_pos.mpr (realDecay_lt hs)).ne')).const_mul 1.2255
    rw [show (2/3:ℝ)-1 = -1/3 by norm_num] at hp
    unfold realPrimitive realBound
    convert hp using 1
    ring
  have h2 (s : ℝ) (hs : s ∈ Set.Ioi (0:ℝ)) : 0 ≤ realBound s :=
    mul_nonneg (exp_pos _).le (rpow_nonneg (sub_pos.mpr (realDecay_lt hs)).le _)
  have h3 : Tendsto realPrimitive atTop (𝓝 1.2255) := by
    have hd : Tendsto realDecay atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
        (by norm_num : (-1000/817:ℝ) < 0) tendsto_id)
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hd).rpow_const
      (p := (2/3:ℝ)) (Or.inr (by norm_num))
    simpa using! h.const_mul 1.2255
  refine ⟨integrableOn_Ioi_deriv_of_nonneg h0.continuousWithinAt h1 h2 h3, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg h0.continuousWithinAt h1 h2 h3]
  norm_num [realPrimitive, realDecay, Real.zero_rpow]

theorem real_majorant (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval)
    (hs : 0 < s) : |kernel0 x β s| ≤ realBound s - (2/3) * realDecay s := by
  have hdec : ‖paramU x β s‖ ≤ realDecay s := by
    obtain ⟨hd,hd1,_⟩ := rectangle_bounds hx hy
    have hd' : 1000 / 817 ≤ ((2-β)*x)⁻¹ := by
      rw [← one_div ((2-β)*x), le_div_iff₀ hd]
      linarith
    rw [paramU, Complex.norm_exp, Complex.re_ofReal_mul, realDecay, exp_le_exp,
      show paramD x β = (((2-β)*x : ℝ) : ℂ) by simp [paramD], ← Complex.ofReal_inv,
      Complex.ofReal_re]
    exact (mul_le_mul_of_nonpos_left hd' (neg_nonpos.mpr hs.le)).trans_eq (by ring)
  have hl := log_sub_majorant hdec (realDecay_lt hs)
  have hp := sub_pos.mpr (realDecay_lt hs)
  have hk : |kernel0 x β s| ≤ (1-realDecay s) ^ (-1/3:ℝ) - 1 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← paramK_real hx hy hs]
    unfold paramK
    refine (exp_sub_majorant _).trans ?_
    rw [norm_mul, Real.rpow_def_of_pos hp]
    have hlog := mul_le_mul (paramT_real hx hy) hl (norm_nonneg _) (by norm_num)
    have hle := exp_le_exp.mpr (hlog.trans_eq
      (by ring : 1/3 * -log (1-realDecay s) = log (1-realDecay s) * (-1/3)))
    linarith
  have hb := rpow_one_add_le_one_add_mul_self
    (by linarith [realDecay_lt hs] : -1 ≤ -realDecay s) (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  rw [← sub_eq_add_neg, show (2/3:ℝ) = 1 + -1/3 by norm_num,
    Real.rpow_add hp, Real.rpow_one] at hb
  unfold realBound
  nlinarith

theorem weighted_majorant (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval)
    (hs : 0 < s) : exp s * |kernel0 x β s| ≤
      realBound s + (1/3) * exp ((-183/817)*s) := by
  have hp := sub_pos.mpr (realDecay_lt hs)
  have he : exp s * realDecay s = exp ((-183/817)*s) := by
    rw [realDecay, ← exp_add]
    congr 1
    ring
  have ht : exp s - 1 ≤ exp s * (1-realDecay s) := by
    have h : exp s * realDecay s ≤ 1 := by
      rw [he, exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le
    linarith
  have hb : (1-realDecay s) * (1-realDecay s) ^ (-1/3:ℝ) ≤ 1 := by
    have h := Real.rpow_add hp 1 (-1/3)
    rw [Real.rpow_one] at h
    rw [← h]
    exact Real.rpow_le_one hp.le (sub_le_self _ (exp_pos _).le) (by norm_num)
  have ht' : (exp s - 1) * (1-realDecay s) ^ (-1/3:ℝ) ≤ exp s := by
    refine (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hp.le _)).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (exp_pos _).le hb
  rw [← he]
  refine (mul_le_mul_of_nonneg_left (real_majorant hx hy hs) (exp_pos _).le).trans ?_
  unfold realBound
  linarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ realDecay s from (exp_pos _).le)]

end Unified.Local19
