import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Polynomial
noncomputable section
namespace Unified.Theory09

private theorem primitive (p : ℝ[X]) (v : ℝ) :
    ∃ q : ℝ[X], derivative q = p ∧ q.eval 0 = v := by
  have ha : ∃ q : ℝ[X], derivative q = p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨f,hf⟩ := hp
      obtain ⟨g,hg⟩ := hq
      exact ⟨f+g, by rw [map_add,hf,hg]⟩
    | monomial n a =>
      exact ⟨monomial (n+1) (a / ((n:ℝ)+1)), by
        rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]⟩
  obtain ⟨q,hq⟩ := ha
  exact ⟨q+C (v-q.eval 0), by simp [hq], by simp⟩

private theorem primitive_error {p : ℝ[X]} {f g : ℝ → ℝ} {R ε : ℝ}
    (hR : 1 ≤ R) (he : 0 ≤ ε) (hf : ∀ x, HasDerivAt f (g x) x)
    (hz : p.eval 0 = f 0)
    (hb : ∀ x ∈ Icc (-R) R, |p.derivative.eval x - g x| ≤ ε) :
    ∀ x ∈ Icc (-R) R, |p.eval x - f x| ≤ ε*R := by
  intro x hx
  have hd (y : ℝ) := (p.hasDerivAt y).sub (hf y)
  have h0 : (0:ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hl := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt)
    (fun y hy => (Real.norm_eq_abs _).le.trans (hb y hy)) h0 hx
  simpa only [Pi.sub_apply, Real.norm_eq_abs, hz, sub_self, sub_zero] using
    hl.trans (mul_le_mul_of_nonneg_left
      (show ‖x - 0‖ ≤ R by rw [sub_zero,Real.norm_eq_abs]; exact abs_le.mpr hx) he)

/-- Approximate the second derivative on the difference interval and
integrate twice with the correct constants at zero. -/
theorem approx_two {f g h : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (hh : Continuous h)
    {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ p : ℝ[X], ∀ x ∈ Icc (-R) R, |p.eval x - f x| ≤ ε ∧
      |p.derivative.eval x - g x| ≤ ε ∧ |p.derivative.derivative.eval x - h x| ≤ ε := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  let d := ε / R^2
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨r,hb⟩ := exists_polynomial_near_of_continuousOn (-R) R h hh.continuousOn d hd
  obtain ⟨q,hq,hq₀⟩ := primitive r (g 0)
  obtain ⟨p,hp,hp₀⟩ := primitive q (f 0)
  have h₁ := primitive_error hR hd.le hg hq₀ (fun x hx => by rw [hq]; exact (hb x hx).le)
  have h₂ := primitive_error hR (mul_pos hd hr).le hf hp₀ (fun x hx => by rw [hp]; exact h₁ x hx)
  have heq : d*R*R = ε := by unfold d; field_simp
  have hu : d ≤ d*R := le_mul_of_one_le_right hd.le hR
  have hv : d*R ≤ ε := heq ▸ le_mul_of_one_le_right (mul_pos hd hr).le hR
  refine ⟨p,fun x hx => ?_⟩
  rw [hp,hq]
  exact ⟨(h₂ x hx).trans_eq heq, (h₁ x hx).trans hv, (hb x hx).le.trans (hu.trans hv)⟩

/-- Finite sums of separated polynomial factors. -/
inductive Separated : (ℝ → ℝ → ℝ) → Prop
  | pure (p q : ℝ[X]) : Separated (fun x y => p.eval x * q.eval y)
  | add {F G} : Separated F → Separated G → Separated (fun x y => F x y + G x y)

theorem Separated.mul_diff {F} (h : Separated F) :
    Separated (fun x y => F x y * (x-y)) := by
  induction h with
  | pure p q =>
    convert Separated.add (.pure (p*X) q) (.pure p (-(q*X))) using 1
    funext x y
    simp only [eval_mul, eval_X, eval_neg]
    ring
  | add _ _ ih ij =>
    simp only [add_mul]
    exact .add ih ij

theorem separated_diff (p : ℝ[X]) : Separated (fun x y => p.eval (x-y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact .add hp hq
  | monomial n a =>
    simp only [eval_monomial]
    induction n with
    | zero => simpa using Separated.pure (C a) 1
    | succ n ih =>
      simp only [pow_succ, ← mul_assoc]
      exact ih.mul_diff

/-- The cutoff on each variable is applied to every factor separately.
No restriction on the post-jump state enters this estimate. -/
def cutKernel (χ : ℝ → ℝ) (p : ℝ[X]) (ε x y : ℝ) :=
  χ x * χ y * p.eval (x-y) / (1+ε)

theorem cut_unit {R ε : ℝ} {f χ : ℝ → ℝ} {p : ℝ[X]}
    (he : 0 < ε) (hc : ∀ x, |χ x| ≤ 1) (hs : ∀ x, χ x ≠ 0 → |x| ≤ R)
    (hf : ∀ t, |f t| ≤ 1) (hp : ∀ t ∈ Icc (-(2*R)) (2*R), |p.eval t - f t| ≤ ε)
    (x y : ℝ) : |cutKernel χ p ε x y| ≤ 1 := by
  by_cases hx : χ x = 0
  · simp [cutKernel,hx]
  by_cases hy : χ y = 0
  · simp [cutKernel,hy]
  have ht : x-y ∈ Icc (-(2*R)) (2*R) :=
    abs_le.mp ((abs_sub x y).trans (by linarith [hs x hx,hs y hy]))
  have hp' : |p.eval (x-y)| ≤ 1+ε := by
    linarith [abs_sub_abs_le_abs_sub (p.eval (x-y)) (f (x-y)),hp _ ht,hf (x-y)]
  rw [cutKernel, abs_div, abs_of_pos (by positivity : 0 < 1+ε),
    div_le_iff₀ (by positivity),abs_mul,abs_mul]
  have hxy := mul_le_mul (hc x) (hc y) (abs_nonneg _) zero_le_one
  simpa only [one_mul] using mul_le_mul hxy hp' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1*1)

theorem normalized_pairing_unit {μ : Measure ℝ} [SFinite μ] {w : ℝ → ℝ}
    (hw : Integrable w μ) (hn : ∀ y, 0 ≤ w y)
    {F : ℝ → ℝ → ℝ} (hF : ∀ x y, |F x y| ≤ 1) :
    |(∫ p : ℝ × ℝ, w p.1 * w p.2 * F p.1 p.2 ∂μ.prod μ) / (∫ y, w y ∂μ)^2| ≤ 1 := by
  have hb : |∫ p : ℝ × ℝ, w p.1 * w p.2 * F p.1 p.2 ∂μ.prod μ| ≤ (∫ y, w y ∂μ)^2 := by
    rw [← Real.norm_eq_abs, sq, ← integral_prod_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hw.mul_prod hw) ?_)
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (hn _) (hn _))]
    exact mul_le_of_le_one_right (mul_nonneg (hn _) (hn _)) (hF _ _)
  by_cases hz : (∫ y, w y ∂μ) = 0
  · simp [hz]
  rw [abs_div,abs_of_nonneg (sq_nonneg (∫ y, w y ∂μ)),div_le_iff₀ (sq_pos_of_ne_zero hz),one_mul]
  exact hb

#print axioms approx_two
#print axioms separated_diff
#print axioms cut_unit
#print axioms normalized_pairing_unit
end Unified.Theory09
