import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Real
noncomputable section
namespace Unified.Group07

def tangentLambda (h : ℝ) := h^2 / (exp h - 1 - h)
def tangentValue (h : ℝ) := exp (-h) * (tangentLambda h - 1 + h)
def tangentTest (h s : ℝ) := tangentLambda h * (1 - exp (-s)) / s - exp (-s)
def expRemainder (s : ℝ) := (exp s - 1 - s) / s^2

private theorem auxiliary_sign (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ (s - 2) * exp s + s + 2 := by
  let g := fun x : ℝ => (x - 2) * exp x + x + 2
  have d (x : ℝ) : HasDerivAt g ((x - 1) * exp x + 1) x := by
    convert ((((hasDerivAt_id' x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id' x)).add_const 2 using 1
    ring
  have mon : Monotone g := monotone_of_deriv_nonneg
    (fun x => (d x).differentiableAt) fun x => by
      rw [(d x).deriv]
      have key := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
      rw [← exp_add, neg_add_cancel, exp_zero] at key
      linarith
  have gz : g 0 = 0 := by norm_num [g]
  exact gz.ge.trans (mon hs)

private theorem remainder_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt expRemainder (((s - 2) * exp s + s + 2) / s^3) s := by
  have num := ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id' s)
  have den := (hasDerivAt_id' s).pow 2
  convert num.div den (pow_ne_zero 2 hs.ne') using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp
  ring

theorem expRemainder_mono : MonotoneOn expRemainder (Ioi (0 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
  · exact fun _ hx => (remainder_deriv (mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  · exact fun _ hx =>
      (remainder_deriv (mem_Ioi.mp (interior_subset hx))).differentiableAt.differentiableWithinAt
  intro s hs
  have h := mem_Ioi.mp (interior_subset hs)
  rw [(remainder_deriv h).deriv]
  exact div_nonneg (auxiliary_sign s h.le) (pow_nonneg h.le _)

theorem tangentLambda_pos {h : ℝ} (hh : 0 < h) : 0 < tangentLambda h := by
  exact div_pos (pow_pos hh _) (by linarith [add_one_lt_exp hh.ne'])

private theorem tangent_deriv (h : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (tangentTest h) (exp (-s) * (1 - tangentLambda h * expRemainder s)) s := by
  have e := (hasDerivAt_id' s).neg.exp
  have u := ((e.const_sub 1).const_mul (tangentLambda h)).div (hasDerivAt_id' s) hs.ne'
  convert u.sub e using 1
  · rfl
  simp only [expRemainder, Pi.neg_apply, exp_neg]
  have ep := exp_pos s
  field_simp
  ring

theorem exponential_tangent_maximum {h : ℝ} (hh : 0 < h) :
    (∀ s : ℝ, 0 < s → tangentTest h s ≤ tangentTest h h) ∧ tangentTest h h = tangentValue h := by
  have hd : 0 < exp h - 1 - h := by linarith [add_one_lt_exp hh.ne']
  have he : tangentLambda h * expRemainder h = 1 := by
    unfold tangentLambda expRemainder
    field_simp
  have hp := tangentLambda_pos hh
  constructor
  · intro s hs
    have sp := hs
    rcases le_total s h with sh | hs'
    · have d (x) (hx : x ∈ Icc s h) := tangent_deriv h (sp.trans_le hx.1)
      have m : MonotoneOn (tangentTest h) (Icc s h) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s h)
          (fun x hx => (d x hx).continuousAt.continuousWithinAt)
          (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        have b : x ∈ Icc s h := interior_subset hx
        rw [(d x b).deriv]
        exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr
          ((mul_le_mul_of_nonneg_left (expRemainder_mono (sp.trans_le b.1) hh b.2) hp.le).trans he.le))
      exact m (left_mem_Icc.mpr sh) (right_mem_Icc.mpr sh) sh
    · have d (x) (hx : x ∈ Icc h s) := tangent_deriv h (hh.trans_le hx.1)
      have m : AntitoneOn (tangentTest h) (Icc h s) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc h s)
          (fun x hx => (d x hx).continuousAt.continuousWithinAt)
          (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        have b : x ∈ Icc h s := interior_subset hx
        rw [(d x b).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr
          (he.ge.trans (mul_le_mul_of_nonneg_left (expRemainder_mono hh (hh.trans_le b.1) b.1) hp.le)))
      exact m (left_mem_Icc.mpr hs') (right_mem_Icc.mpr hs') hs'
  · unfold tangentTest tangentValue tangentLambda
    rw [exp_neg]
    have hp' := exp_pos h
    field_simp
    ring

end Unified.Group07

#check Unified.Group07.expRemainder_mono
#print axioms Unified.Group07.expRemainder_mono
#check Unified.Group07.tangentLambda_pos
#print axioms Unified.Group07.tangentLambda_pos
#check Unified.Group07.exponential_tangent_maximum
#print axioms Unified.Group07.exponential_tangent_maximum
