import Unified.Local16.ZoomSmooth
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Set Unified.Gaussian
open scoped ContDiff
noncomputable section
namespace Unified.Local16.Control

variable {n : ℕ} {χ : ℝ → ℝ} {ψ : Fin n → ℝ → ℝ}
  {η H B : ℝ} {r : Fin n → ℝ}

/-- The constant term vanishes on differentiating. -/
def zoomBlend (u a : ℝ) (χ : ℝ → ℝ) (ψ : Fin n → ℝ → ℝ) (r : Fin n → ℝ) (x : ℝ) :=
  u - a * χ x + ∑ i, r i * ψ i x

theorem zoomBlend_deriv (u a : ℝ) (r : Fin n → ℝ)
    (hc : ContDiff ℝ ∞ χ) (hp : ∀ i, ContDiff ℝ ∞ (ψ i)) :
    deriv (zoomBlend u a χ ψ r) = zoomBlend 0 a (deriv χ) (fun i => deriv (ψ i)) r := by
  funext x
  have hs : HasDerivAt (fun y => ∑ i, r i * ψ i y) (∑ i, r i * deriv (ψ i) x) x :=
    HasDerivAt.fun_sum (A := fun i y => r i * ψ i y) fun i _ =>
      ((hp i).differentiable (by simp) x).hasDerivAt.const_mul _
  have hd := ((((hc.differentiable (by simp) x).hasDerivAt.const_mul a).const_sub u).add hs).deriv
  unfold zoomBlend
  rw [zero_sub]
  exact hd

theorem zoomBlend_bound {a h : ℝ} {k : Fin n → ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hr : ∀ i, r i ∈ Icc (0:ℝ) (1/2)) (hc : ∀ x, |χ x| ≤ h)
    (hp : ∀ i x, |ψ i x| ≤ k i) (x : ℝ) :
    |zoomBlend 0 a χ ψ r x| ≤ h + ∑ i, k i := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [zero_sub,abs_neg,abs_mul,abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (hc x)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (hr i).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((hr i).2.trans (by norm_num))).trans (hp i x)

/-- A common bound for the two derivatives over the entire coefficient box. -/
theorem zoomBlend_uniform (hc : IsTest χ) (hp : ∀ i, IsTest (ψ i)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ a ∈ Icc (0:ℝ) 1, ∀ r : Fin n → ℝ,
      (∀ i, r i ∈ Icc (0:ℝ) (1/2)) →
      (∀ x, |deriv (zoomBlend 1 a χ ψ r) x| ≤ H) ∧
      (∀ x, |deriv (deriv (zoomBlend 1 a χ ψ r)) x| ≤ H) := by
  obtain ⟨h,hh,h₁,h₂⟩ := zoom_derivatives hc
  choose k hk k₁ k₂ using fun i => zoom_derivatives (hp i)
  refine ⟨h + ∑ i, k i,add_nonneg hh (Finset.sum_nonneg fun i _ => hk i),?_⟩
  intro a ha r hr
  rw [zoomBlend_deriv 1 a r hc.1 (fun i => (hp i).1)]
  refine ⟨zoomBlend_bound ha hr h₁ k₁,?_⟩
  have cd {f : ℝ → ℝ} (hf : IsTest f) : ContDiff ℝ ∞ (deriv f) :=
    (hf.1.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  rw [zoomBlend_deriv 0 a r (cd hc) (fun i => cd (hp i))]
  exact zoomBlend_bound ha hr h₂ k₂

/-- Uniform bounds for the logarithm on a positive range, using a single
derivative constant of the form required by short_spatial. -/
theorem zoom_log_bounds {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : 0 < η) (hb : 0 ≤ B) (hh : 0 ≤ H) (hr : ∀ x, f x ∈ Icc η B)
    (h₁ : ∀ x, |deriv f x| ≤ H) (h₂ : ∀ x, |deriv (deriv f) x| ≤ H) :
    let A := fun x => Real.log (f x)
    let L := max (H / η) ((H * B + H * H) / η^2)
    ContDiff ℝ ∞ A ∧ (∀ x, |A x| ≤ |Real.log η| + |Real.log B|) ∧
    (∀ x, |deriv A x| ≤ L) ∧ (∀ x, |deriv (deriv A) x| ≤ L) := by
  have pos (x) := he.trans_le (hr x).1
  have hd (x) := (hf.differentiable (by simp) x).hasDerivAt
  have hd' := (hf.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have eq : deriv (fun x => Real.log (f x)) = fun x => deriv f x / f x :=
    funext fun x => ((hd x).log (pos x).ne').deriv
  refine ⟨hf.log (fun x => (pos x).ne'),?_,?_,?_⟩
  · intro x
    refine abs_le.mpr ⟨?_,?_⟩
    · exact (neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans
        ((neg_abs_le _).trans (Real.log_le_log he (hr x).1))
    · exact (Real.log_le_log (pos x) (hr x).2).trans
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  · intro x
    rw [eq,abs_div,abs_of_pos (pos x)]
    exact le_max_of_le_left (div_le_div₀ hh (h₁ x) he (hr x).1)
  · intro x
    rw [eq,((hd'.differentiable (by simp) x).hasDerivAt.fun_div (hd x) (pos x).ne').deriv,
      abs_div,abs_of_pos (sq_pos_of_pos (pos x))]
    refine le_max_of_le_right (div_le_div₀ (by positivity) ?_ (sq_pos_of_pos he)
      (pow_le_pow_left₀ he.le (hr x).1 2))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (pos x)]
    exact add_le_add (mul_le_mul (h₂ x) (hr x).2 (pos x).le hh)
      (mul_self_le_mul_self (abs_nonneg _) (h₁ x))

end Unified.Local16.Control
