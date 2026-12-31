import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open MeasureTheory Set Real Filter Topology
noncomputable section
namespace CertBernstein
set_option maxHeartbeats 1600000

def den (v s : ℝ) := 1-v+v*exp s
def arg (v s : ℝ) := v*exp s / den v s
def shift (J : ℝ → ℝ) (v s : ℝ) := J (arg v s) / den v s ^ 6
def D (J : ℝ → ℝ) (v : ℝ) := v*(1-v)*deriv J v - 6*v*J v
def base (d s : ℝ) := 1-exp (-(s/d))
def weight (p d s : ℝ) := base d s ^ p - 1
def kernel (p d s : ℝ) := base d s ^ (p-1) - 1
def charge (p d s : ℝ) := kernel p d s - weight p d s
def R (p d : ℝ) (J : ℝ → ℝ) (v : ℝ) :=
  J v - ∫ s in Ioi (0:ℝ), kernel p d s * shift (D J) v s

variable {p d v κ : ℝ} {J : ℝ → ℝ}

theorem den_pos (hv : v ∈ Icc (0:ℝ) 1) (s : ℝ) : 0 < den v s := by
  unfold den
  rcases hv.1.eq_or_lt with h|h
  · simp [← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hv.2) (mul_pos h (exp_pos _))

theorem arg_mem (hv : v ∈ Icc (0:ℝ) 1) (s : ℝ) : arg v s ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (mul_nonneg hv.1 (exp_pos _).le) (den_pos hv s).le,
   (div_le_one (den_pos hv s)).mpr (le_add_of_nonneg_left (sub_nonneg.mpr hv.2))⟩

theorem shift_cont (hv : v ∈ Icc (0:ℝ) 1) (hJ : Continuous J) :
    Continuous (shift J v) := by
  have h : Continuous (den v) := by unfold den; fun_prop
  have ha : Continuous (arg v) :=
    (continuous_const.mul continuous_exp).div h (fun x => (den_pos hv x).ne')
  exact (hJ.comp ha).div (h.pow 6) (fun x => pow_ne_zero _ (den_pos hv x).ne')

theorem shift_deriv (hv : v ∈ Icc (0:ℝ) 1) (hJ : Differentiable ℝ J) (s : ℝ) :
    HasDerivAt (shift J v) (shift (D J) v s) s := by
  have h1 := (Real.hasDerivAt_exp s).const_mul v
  have h2 : HasDerivAt (den v) (v*exp s) s := h1.const_add (1-v)
  have h3 : HasDerivAt (arg v) (arg v s*(1-arg v s)) s := by
    convert h1.div h2 (den_pos hv s).ne' using 1 <;> try rfl
    unfold arg
    field_simp [(den_pos hv s).ne']
    <;> ring
  have h4 := (hJ (arg v s)).hasDerivAt.comp s h3
  convert h4.div (h2.pow 6) (pow_ne_zero _ (den_pos hv s).ne') using 1 <;> try rfl
  simp only [shift,D,Function.comp_apply]
  unfold arg
  norm_num
  field_simp [(den_pos hv s).ne']
  <;> ring

theorem base_pos (hd : 0 < d) {s : ℝ} (hs : 0 < s) : 0 < base d s :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hs hd)))

theorem charge_eq (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    charge p d s = exp (-(s/d)) * base d s ^ (p-1) := by
  unfold charge kernel weight
  rw [Real.rpow_sub_one (base_pos hd hs).ne']
  field_simp [(base_pos hd hs).ne']
  unfold base
  ring

theorem weight_deriv (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (weight p d) (p/d*charge p d s) s := by
  have h : HasDerivAt (base d) (exp (-(s/d))/d) s := by
    convert ((((hasDerivAt_id' s).div_const d).neg.exp).const_sub 1) using 1 <;> try rfl
    all_goals simp only [Pi.neg_apply] <;> ring
  convert (h.rpow_const (p := p) (Or.inl (base_pos hd hs).ne')).sub_const 1 using 1 <;> try rfl
  rw [charge_eq hd hs]
  ring

theorem weight_cont (hp : 0 < p) (d : ℝ) : Continuous (weight p d) := by
  have h : Continuous (base d) := by unfold base; fun_prop
  exact (h.rpow_const (fun _ => Or.inr hp.le)).sub continuous_const

theorem weight_nonpos (hp : 0 < p) (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    weight p d s ≤ 0 :=
  sub_nonpos.mpr (rpow_le_one (base_pos hd hs).le (sub_le_self _ (exp_pos _).le) hp.le)

theorem charge_int (hp : 0 < p) (hd : 0 < d) :
    IntegrableOn (charge p d) (Ioi 0) := by
  have he : Tendsto (fun s : ℝ => exp (-(s/d))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hd)
  have hw : Tendsto (weight p d) atTop (𝓝 ((1-(0:ℝ))^p - 1)) :=
    ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
      (he.const_sub 1)).sub_const 1
  have hi : IntegrableOn (fun s => p/d*charge p d s) (Ioi 0) := by
    apply integrableOn_Ioi_deriv_of_nonneg (weight_cont hp d).continuousAt.continuousWithinAt
      (fun s hs => weight_deriv hd (mem_Ioi.mp hs)) _ hw
    intro s hs
    rw [charge_eq hd (mem_Ioi.mp hs)]
    exact mul_nonneg (div_pos hp hd).le
      (mul_nonneg (exp_pos _).le (rpow_nonneg (base_pos hd (mem_Ioi.mp hs)).le _))
  refine IntegrableOn.congr_fun (hi.const_mul (p/d)⁻¹) ?_ measurableSet_Ioi
  intro x _
  exact inv_mul_cancel_left₀ (div_pos hp hd).ne' _

theorem transfer_integrable (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < d)
    (hv : v ∈ Icc (0:ℝ) 1) (hD : Continuous (D J)) :
    IntegrableOn (fun s => kernel p d s * shift (D J) v s) (Ioi 0) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hD.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl,zero_le_one⟩)
  have hk : ContinuousOn (kernel p d) (Ioi 0) := by
    have hb : Continuous (base d) := by unfold base; fun_prop
    exact (hb.continuousOn.rpow_const (fun s hs => Or.inl
      (base_pos hd (mem_Ioi.mp hs)).ne')).sub continuousOn_const
  refine ((charge_int hp hd).mul_const M).mono'
    ((hk.mul (shift_cont hv hD).continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' := mem_Ioi.mp hs
  have hk0 : 0 ≤ kernel p d s := sub_nonneg.mpr
    (one_le_rpow_of_pos_of_le_one_of_nonpos (base_pos hd hs')
      (sub_le_self _ (exp_pos _).le) (sub_nonpos.mpr hp'))
  have hden : 1 ≤ den v s := by
    unfold den
    nlinarith [mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr hs'.le) hv.1]
  have hm : ‖shift (D J) v s‖ ≤ M := by
    rw [shift,norm_div,Real.norm_eq_abs (den v s ^ 6),abs_of_pos (pow_pos (den_pos hv s) _)]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ hden)).trans (hM _ (arg_mem hv s))
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hk0]
  exact (mul_le_mul_of_nonneg_left hm hk0).trans
    (mul_le_mul_of_nonneg_right (show kernel p d s ≤ charge p d s by unfold charge; linarith [weight_nonpos hp hd hs']) hM0)

theorem transfer_sign (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < d)
    (hv : v ∈ Icc (0:ℝ) 1) (hJ : Differentiable ℝ J) (hD : Continuous (D J))
    (hj : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ J x)
    (hk : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ κ*J x - D J x) (hc : κ ≤ p/d) :
    0 ≤ R p d J v := by
  let g := fun s => weight p d s * shift J v s
  let dg := fun s => p/d * charge p d s * shift J v s + weight p d s * shift (D J) v s
  let φ := fun s => kernel p d s * shift (D J) v s
  have hi : IntegrableOn φ (Ioi 0) := transfer_integrable hp hp' hd hv hD
  have H (s : ℝ) (hs : 0 < s) : φ s ≤ dg s := by
    have hx := arg_mem hv s
    have h1 : shift (D J) v s ≤ p/d * shift J v s := by
      unfold shift
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((sub_nonneg.mp (hk _ hx)).trans
        (mul_le_mul_of_nonneg_right hc (hj _ hx))) (pow_pos (den_pos hv s) _).le
    have h2 : 0 ≤ charge p d s := by
      rw [charge_eq hd hs]
      exact mul_nonneg (exp_pos _).le (rpow_nonneg (base_pos hd hs).le _)
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    unfold φ dg
    unfold charge at h3 ⊢
    linarith only [h3]
  have bound (b : ℝ) (hb : 0 < b) : (∫ s in (0:ℝ)..b, φ s) ≤ J v := by
    have hI : IntegrableOn φ (Icc 0 b) :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr (hi.mono_set Ioc_subset_Ioi_self)
    have hF : Continuous g := (weight_cont hp d).mul (shift_cont hv hJ.continuous)
    have hG (s : ℝ) (hs : s ∈ Ioo 0 b) : HasDerivWithinAt g (dg s) (Ioi s) s :=
      ((weight_deriv (p := p) hd hs.1).mul (shift_deriv hv hJ s)).hasDerivWithinAt
    have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hb.le
      hF.continuousOn hG hI (fun s hs => H s hs.1)
    have h0 : g 0 = -J v := by
      simp [g,weight,base,shift,arg,den,Real.zero_rpow hp.ne',show 1-v+v = 1 by ring]
    have hb' : g b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (weight_nonpos hp hd hb)
      (div_nonneg (hj _ (arg_mem hv b)) (pow_pos (den_pos hv b) _).le)
    linarith only [h,h0,hb']
  apply sub_nonneg.mpr
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
    ((eventually_gt_atTop (0:ℝ)).mono fun b hb => bound b hb)

theorem bernstein_transfer_sign (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < d)
    (P : Polynomial ℝ) (_h0 : P.eval 0 = 0)
    (hj : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ P.eval x)
    (hk : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ κ*P.eval x - D (fun y => P.eval y) x)
    (hc : κ ≤ p/d) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ R p d (fun y => P.eval y) v := by
  refine transfer_sign hp hp' hd hv P.differentiable ?_ hj hk hc
  have he : deriv (fun y => P.eval y) = fun x => P.derivative.eval x :=
    funext fun x => (P.hasDerivAt x).deriv
  unfold D
  rw [he]
  exact ((continuous_id.mul (continuous_const.sub continuous_id)).mul
    P.derivative.differentiable.continuous).sub
      ((continuous_const.mul continuous_id).mul P.differentiable.continuous)

#print axioms transfer_integrable
#print axioms bernstein_transfer_sign
end CertBernstein

