import Unified.Theory09.Approximation
import Unified.Theory09.Weighted
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Filter Topology Set Polynomial
open scoped ContDiff
noncomputable section
namespace Unified.Theory09

theorem Window.next {χ : ℝ → ℝ} {c R K : ℝ} (h : Window χ c R K)
    (hb : ∀ x, |deriv χ x| ≤ K) : Window (deriv χ) 0 R K := by
  refine ⟨hb,?_,?_⟩
  · intro x hx
    have he : χ =ᶠ[𝓝 x] fun _ => c :=
      ((continuous_abs.tendsto x).eventually (gt_mem_nhds hx)).mono h.inner
    rw [he.deriv_eq,deriv_const]
  · intro x hx
    have he : χ =ᶠ[𝓝 x] fun _ => 0 :=
      ((continuous_abs.tendsto x).eventually (lt_mem_nhds hx)).mono h.outer
    rw [he.deriv_eq,deriv_const]

def baseCut : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def cut (R x : ℝ) := baseCut (R⁻¹*x)

private theorem dilate_compact {f : ℝ → ℝ} (hf : HasCompactSupport f) {a : ℝ}
    (ha : a ≠ 0) : HasCompactSupport (fun x => f (a*x)) := by
  simpa only [smul_eq_mul] using hf.comp_smul ha

theorem cut_data {R : ℝ} (hr : 1 ≤ R) :
    ContDiff ℝ ∞ (cut R) ∧ HasCompactSupport (cut R) ∧ Window (cut R) 1 R 1 := by
  have hp : 0 < R := zero_lt_one.trans_le hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (show ContDiff ℝ ∞ baseCut from baseCut.contDiff).comp
      (show ContDiff ℝ ∞ (fun x : ℝ => R⁻¹*x) from contDiff_const.mul contDiff_id)
  · exact dilate_compact (f := baseCut) baseCut.hasCompactSupport (inv_ne_zero hp.ne')
  · intro x
    unfold cut
    rw [abs_of_nonneg baseCut.nonneg]
    exact baseCut.le_one
  · intro x hx
    exact baseCut.one_of_mem_closedBall (x := R⁻¹*x) (by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hp),
        ← div_eq_inv_mul,div_le_iff₀ hp]
      change |x| ≤ 1*R
      rw [one_mul]
      exact hx.le)
  · intro x hx
    exact baseCut.zero_of_le_dist (x := R⁻¹*x) (by
      rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,le_div_iff₀ hp]
      exact hx.le)

theorem cut_uniform :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ K ≥ L, ∀ R ≥ (1:ℝ),
      Window (cut R) 1 R K ∧ Window (deriv (cut R)) 0 R K ∧
      Window (deriv (deriv (cut R))) 0 R K := by
  have hd := (contDiff_infty_iff_deriv.mp
    (show ContDiff ℝ ∞ baseCut from baseCut.contDiff)).2
  obtain ⟨A,hA⟩ := baseCut.hasCompactSupport.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨B,hB⟩ := baseCut.hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp hd).2.continuous
  refine ⟨max 1 (max A B),le_max_left _ _,fun K hK R hr => ?_⟩
  have hp : 0 < R := zero_lt_one.trans_le hr
  have hi : |R⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hp)]; exact inv_le_one_of_one_le₀ hr
  have h := (cut_data hr).2.2
  have h₀ : Window (cut R) 1 R K :=
    ⟨fun x => (h.bound x).trans ((le_max_left _ _).trans hK),h.inner,h.outer⟩
  have h₁ : Window (deriv (cut R)) 0 R K := by
    apply h₀.next
    intro x
    unfold cut
    rw [deriv_comp_mul_left,smul_eq_mul,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hi).trans ?_
    exact (Real.norm_eq_abs _).ge.trans ((hA _).trans (by grind))
  refine ⟨h₀,h₁,h₁.next fun x => ?_⟩
  have e : deriv (cut R) = fun x => R⁻¹ * deriv baseCut (R⁻¹*x) := by
    funext t
    unfold cut
    rw [deriv_comp_mul_left,smul_eq_mul]
  rw [e,deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul,abs_mul,abs_mul]
  refine (mul_le_of_le_one_left (by positivity) hi).trans
    ((mul_le_of_le_one_left (abs_nonneg _) hi).trans ?_)
  exact (Real.norm_eq_abs _).ge.trans ((hB _).trans (by grind))

/-- The same approximant has the value bound at arbitrary states and
all nine cutoff choices for each of the three polynomial jets. -/
theorem weighted_tensor {f g h : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (hh : Continuous h) (hb : ∀ x, |f x| ≤ 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ K ≥ L, ∀ R ≥ (1:ℝ), ∀ ε ∈ Ioc (0:ℝ) 1,
    ∃ p : ℝ[X], SmoothSum (cutKernel (cut R) p ε) ∧
      (∀ x y, |cutKernel (cut R) p ε x y| ≤ 1) ∧
      (∀ t ∈ Icc (-(4*R)) (4*R), |p.eval t - f t| ≤ ε ∧
       |p.derivative.eval t - g t| ≤ ε ∧ |p.derivative.derivative.eval t - h t| ≤ ε) ∧
      Window (cut R) 1 R K ∧ Window (deriv (cut R)) 0 R K ∧
      Window (deriv (deriv (cut R))) 0 R K ∧
      ∀ (P F U V χ ψ : ℝ → ℝ) (c d δ : ℝ), 0 ≤ δ →
      (P = (fun x => p.eval x) ∧ F = f ∨
       P = (fun x => p.derivative.eval x) ∧ F = g ∨
       P = (fun x => p.derivative.derivative.eval x) ∧ F = h) →
      Window χ c R K → Window ψ d R K →
      (∀ x, |U x| ≤ K) → (∀ y, |V y| ≤ K) →
      (∀ x, R ≤ |x| → |U x| ≤ δ) → (∀ y, R ≤ |y| → |V y| ≤ δ) →
      (∀ r, |F r| ≤ K) → ∀ x y,
      |U x * V y * (χ x * ψ y * P (x-y) / (1+ε) - c*d*F (x-y))| ≤
        K^2 * (K^2 * (ε * (1+K))) + δ*K * (K^2*(K+1) + K^2*K) := by
  obtain ⟨L,hl,hw⟩ := cut_uniform
  refine ⟨L,hl,fun K hk R hr ε he => ?_⟩
  obtain ⟨p,hp⟩ := approx_two hf hg hh (R := 4*R) (by linarith) he.1
  obtain ⟨hc,hs,hχ⟩ := cut_data hr
  obtain ⟨h₀,h₁,h₂⟩ := hw K hk R hr
  refine ⟨p,cut_smooth hc hs p ε,cut_unit (R := 2*R) he.1 hχ.bound
    (fun x hx => le_of_not_gt fun h => hx (hχ.outer x h)) hb ?_,hp,h₀,h₁,h₂,?_⟩
  · intro t ht
    rw [show 2*(2*R) = 4*R by ring] at ht
    exact (hp t ht).1
  · intro P F U V χ ψ c d δ hδ hj hχ' hψ hu hv hu' hv' hF
    refine weighted_error (zero_lt_one.trans_le hr) (hl.trans hk) he.1 he.2 hδ
      hχ' hψ hu hv hu' hv' hF ?_
    intro r hr'
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (hp r hr').1
    · exact (hp r hr').2.1
    · exact (hp r hr').2.2

#print axioms weighted_tensor
end Unified.Theory09
