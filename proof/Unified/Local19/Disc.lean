import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
Source: 25b7dffd, components/cert-chebyshev{,-proof}.tex.
The discs are open. Even the extension can be chosen separately at each
real centre. Only agreement on the part of the real interval in that disc
is used, so no real differentiability across an endpoint is assumed.
-/

open Filter Metric Set
open scoped Topology

namespace Unified.Local19

/-- Local analytic extensions with the specified radius and uniform modulus bound. -/
def DiscBound (s : Set ℝ) (f : ℝ → ℝ) (b A : ℝ) : Prop :=
  ∀ x ∈ s, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (x : ℂ) b) ∧
    (∀ z ∈ ball (x : ℂ) b, ‖F z‖ ≤ A) ∧
    ∀ y ∈ s, (y : ℂ) ∈ ball (x : ℂ) b → F y = (f y : ℂ)

/-- Obtain the full radius by taking the limit of estimates on smaller circles. -/
theorem cauchy_openDisc {F : ℂ → ℂ} {c : ℂ} {b A : ℝ} (hb : 0 < b)
    (hF : AnalyticOnNhd ℂ F (ball c b)) (hA : ∀ z ∈ ball c b, ‖F z‖ ≤ A)
    (n : ℕ) : ‖iteratedDeriv n F c‖ ≤ n.factorial * A / b ^ n := by
  have hlim : Tendsto (fun r : ℝ => (n.factorial : ℝ) * A / r ^ n) (𝓝[<] b)
      (𝓝 ((n.factorial : ℝ) * A / b ^ n)) :=
    tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.pow n)
      (pow_ne_zero _ hb.ne')
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT hb] with r hr
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr.1
    (hF.differentiableOn.diffContOnCl_ball (closedBall_subset_ball hr.2))
    (fun z hz => hA z (closedBall_subset_ball hr.2 (sphere_subset_closedBall hz)))

theorem real_iteratedDeriv {F : ℂ → ℂ} {x : ℝ} (hF : AnalyticAt ℂ F (x : ℂ))
    (n : ℕ) : iteratedDeriv n (fun t : ℝ => (F t).re) x =
      (iteratedDeriv n F (x : ℂ)).re := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', ← ih hF.deriv]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
      hF.eventually_analyticAt] with t ht
    exact ht.differentiableAt.hasDerivAt.real_of_complex.deriv

variable {s : Set ℝ} {f : ℝ → ℝ} {b A x : ℝ}

theorem DiscBound.germ (hf : DiscBound s f b A) (hb : 0 < b) (hx : x ∈ s) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (x : ℂ) b) ∧
      (∀ z ∈ ball (x : ℂ) b, ‖F z‖ ≤ A) ∧
      f =ᶠ[𝓝[s] x] (fun y : ℝ => (F y).re) := by
  obtain ⟨F, hF, hA, he⟩ := hf x hx
  refine ⟨F, hF, hA, ?_⟩
  have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[s] x) (𝓝 (x : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, ht (ball_mem_nhds _ hb)] with y hy hy'
  rw [he y hy hy', Complex.ofReal_re]

theorem DiscBound.continuousOn (hf : DiscBound s f b A) (hb : 0 < b) :
    ContinuousOn f s := by
  intro x hx
  obtain ⟨F, hF, _, he⟩ := hf.germ hb hx
  have hd := (hF _ (mem_ball_self hb)).differentiableAt.hasDerivAt
  exact hd.real_of_complex.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem he hx

theorem DiscBound.interior_estimate (hf : DiscBound s f b A) (hb : 0 < b)
    (hx : s ∈ 𝓝 x) (n : ℕ) :
    ContDiffAt ℝ n f x ∧ |iteratedDeriv n f x| ≤ n.factorial * A / b ^ n := by
  obtain ⟨F, hF, hA, he⟩ := hf.germ hb (mem_of_mem_nhds hx)
  rw [nhdsWithin_eq_nhds.mpr hx] at he
  have han := hF _ (mem_ball_self hb)
  refine ⟨han.contDiffAt.real_of_complex.congr_of_eventuallyEq he, ?_⟩
  rw [he.iteratedDeriv_eq n, real_iteratedDeriv han]
  exact (Complex.abs_re_le_norm _).trans (cauchy_openDisc hb hF hA n)

end Unified.Local19
