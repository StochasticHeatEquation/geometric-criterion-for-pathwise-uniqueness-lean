import Unified.Theory05.Derivative
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Theory05
open Real MeasureTheory

def D (p : Params) := 1 + max p.A 0 + (74/100:ℝ)*max p.B 0

theorem gaussian_square (t : ℝ) : t^2*gauss t ≤ 74/100 := by
  have h := Real.add_one_le_exp (t^2/2-1)
  have e : t^2/2 ≤ exp (t^2/2-1) := by linarith
  have e' := mul_le_mul_of_nonneg_right e (exp_pos (-t^2/2)).le
  rw [← exp_add, show t^2/2-1 + -t^2/2 = -1 by ring, exp_neg] at e'
  have e0 : (exp 1)⁻¹ ≤ 37/100 := by
    rw [inv_le_iff_one_le_mul₀ (exp_pos 1)]
    linarith [exp_one_gt_d9]
  unfold gauss
  linarith

structure Cutoff (p : Params) (R : ℝ) : Prop where
  radius : 0 ≤ R
  lam : 0 < p.lam
  b0 : 0 ≤ p.b
  b1 : p.b < 1
  large : D p ≤ p.lam*(1-p.b)*R^2

theorem exterior {p : Params} {R : ℝ} (hc : Cutoff p R) (θ h w t : ℝ)
    (ht : R ≤ |t|) : F p θ t (factor h w t) (gauss t) ≤ 0 := by
  have hg : 0 < gauss t := exp_pos _
  have h1 : gauss t ≤ 1 := exp_le_one_iff.mpr (by linarith [sq_nonneg t])
  have ha : p.A*gauss t ≤ max p.A 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) hg.le).trans
      (mul_le_of_le_one_right (le_max_right ..) h1)
  have hb : p.B*t^2*gauss t ≤ (74/100:ℝ)*max p.B 0 := by
    rw [mul_assoc, mul_comm (74/100:ℝ)]
    exact mul_le_mul (le_max_left ..) (gaussian_square t)
      (mul_nonneg (sq_nonneg _) hg.le) (le_max_right ..)
  have ht' : R^2 ≤ t^2 := by simpa using pow_le_pow_left₀ hc.radius ht 2
  have hd := hc.large.trans (mul_le_mul_of_nonneg_left ht'
    (mul_nonneg hc.lam.le (sub_nonneg.mpr hc.b1.le)))
  unfold D at hd
  unfold F
  apply mul_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
  linarith only [ha, hb, hd, mul_nonneg (mul_nonneg hc.lam.le hc.b0) (sq_nonneg (t-θ))]

theorem mirror (p : Params) (h w : ℝ) (s : ℤ) (t : ℝ) :
    target p h w (-s) t = target p h w s (-t) := by
  have hg : gauss (-t) = gauss t := by simp [gauss]
  have hw : factor h w (-t) = factor h w t := by simp [factor,hg]
  unfold target
  rw [hw,hg,reflection,original]

theorem split_integral {p : Params} {R : ℝ} (hc : Cutoff p R)
    {w : ℝ} (hw : -1 < w) (h : ℝ) (s : ℤ) {j : ℕ} (hj : 0 < j) (A : ℝ) :
    (∫ t, density (target p h w s) j A t) =
      (∫ t in (0:ℝ)..R, density (target p h w s) j A t) +
      (∫ t in (0:ℝ)..R, density (target p h w (-s)) j A t) := by
  let g := density (target p h w s) j A
  have he : density (target p h w (-s)) j A = fun t => g (-t) := by
    funext t
    simp only [g, density, mirror]
  have hg : Continuous g := density_cont
    (continuous_iff_continuousAt.mpr fun t => (dtarget hw p h s t).continuousAt) hj A
  have hz : ∀ t, t ∉ Set.Ioc (-R) R → g t = 0 := by
    intro t ht
    have hR : R ≤ |t| := by
      by_contra! hh
      exact ht ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2.le⟩
    have hn : target p h w s t ≤ 0 := exterior hc _ _ _ _ hR
    have hp : 0 < exponent j := zero_lt_one.trans_le (exponent_ge hj)
    simp [g,density,max_eq_left hn,Real.zero_rpow hp.ne']
  rw [he, intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_of_le (neg_le_self hc.radius),
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

#print axioms split_integral
end Theory05
