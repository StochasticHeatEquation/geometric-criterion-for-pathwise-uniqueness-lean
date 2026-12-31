import Unified.MildDynamic
import Unified.MildKernelCut

/-! Spatial cutoff for bounded smooth families. Adapt the two private
product calculations in Foundation MildKernelCut to arbitrary tests. -/
open MeasureTheory Set Filter Topology Unified.Mild Unified.Gaussian Unified.Clock
open scoped NNReal ContDiff
noncomputable section
namespace Unified.Local16.WeakTime

variable {T : ℝ≥0} {φ ψ : Family} {A : ℝ}

structure Smooth (T : ℝ≥0) (φ ψ : Family) (A : ℝ) : Prop where
  pos : 0 ≤ A
  smooth : ∀ s, ContDiff ℝ ∞ (φ s)
  measurable : Measurable (Function.uncurry φ)
  value : ContinuousOn (Function.uncurry φ) (strip T)
  dx : ContinuousOn (fun p : ℝ × ℝ => deriv (φ p.1) p.2) (strip T)
  lap : ContinuousOn (Function.uncurry (spaceDeriv φ)) (strip T)
  dt : ContinuousOn (Function.uncurry ψ) (strip T)
  time : ∀ s ∈ Icc (0:ℝ) (T:ℝ), ∀ x, HasDerivAt (fun t => φ t x) (ψ s x) s
  bound : ∀ s ∈ Icc (0:ℝ) (T:ℝ), ∀ x, |φ s x| ≤ A ∧ |deriv (φ s) x| ≤ A ∧
    |spaceDeriv φ s x| ≤ A ∧ |ψ s x| ≤ A

def trim (R : ℕ) (φ : Family) : Family := fun s x => test R x * φ s x

private theorem first_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℕ) (x : ℝ), ‖deriv (test R) x‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := bump.hasCompactSupport.exists_bound_iteratedFDeriv bump.contDiff 1
  refine ⟨B,hB,fun R x => ?_⟩
  let k := ((R : ℝ)+1)⁻¹
  have hk : 0 < k := by unfold k; positivity
  have he : ‖deriv bump (k*x)‖ ≤ B := by
    have hh := hb 1 le_rfl (k*x)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, show 1 = 0+1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero] at hh
    exact hh
  rw [show deriv (test R) x = k * deriv bump (k*x) from deriv_comp_mul_left k bump x,
    norm_mul, Real.norm_of_nonneg hk.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (by simp : (1 : ℝ) ≤ R+1))).trans he

theorem second_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    deriv (deriv (fun w => f w * g w)) x =
      deriv (deriv f) x * g x + deriv f x * deriv g x +
      (deriv f x * deriv g x + f x * deriv (deriv g) x) := by
  have h₁ := hf.differentiable (by simp)
  have h₂ := hg.differentiable (by simp)
  have h₃ := (hf.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'.differentiable (by simp)
  have h₄ := (hg.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'.differentiable (by simp)
  have he : deriv (fun w => f w * g w) = fun w => deriv f w * g w + f w * deriv g w :=
    funext fun w => ((h₁ w).hasDerivAt.mul (h₂ w).hasDerivAt).deriv
  rw [he]
  exact (((h₃ x).hasDerivAt.mul (h₂ x).hasDerivAt).add
    ((h₁ x).hasDerivAt.mul (h₄ x).hasDerivAt)).deriv


theorem Smooth.regular (h : Smooth T φ ψ A) :
    ∃ C, ∀ R, Regular T (trim R φ) (trim R ψ) C := by
  have hA := h.pos
  obtain ⟨B,hB,hb⟩ := first_bound
  obtain ⟨D,hD,hd⟩ := test_second_bound
  refine ⟨D*A+B*A+(B*A+A),fun R => ?_⟩
  have hf := (test_smooth R).1
  have hf' := (hf.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have hf'' := (hf'.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have c₀ := hf.continuous.comp (continuous_snd (X := ℝ))
  have c₁ := hf'.continuous.comp (continuous_snd (X := ℝ))
  have c₂ := hf''.continuous.comp (continuous_snd (X := ℝ))
  have g₀ := h.value
  have g₁ := h.dx
  have g₂ := h.lap
  refine ⟨by positivity, fun s _ => ⟨hf.mul (h.smooth s), (test_smooth R).2.mul_right⟩,
    fun s hs x => (h.time s hs x).const_mul _, ?_, ?_, fun s hs x => ?_⟩
  · exact (((c₂.continuousOn.mul g₀).add (c₁.continuousOn.mul g₁)).add
      ((c₁.continuousOn.mul g₁).add (c₀.continuousOn.mul g₂))).congr
        (fun p _ => second_mul hf (h.smooth p.1) p.2)
  · exact c₀.continuousOn.mul h.dt
  · obtain ⟨hh,hi,hj,hk⟩ := h.bound s hs x
    have ht : |test R x| ≤ 1 := by rw [abs_of_nonneg (test_nonneg R x)]; exact bump.le_one
    have hd' : ‖deriv (deriv (test R)) x‖ ≤ D :=
      (hd R x).trans (div_le_self hD (one_le_pow₀ (by simp)))
    have hb' := hb R x
    rw [Real.norm_eq_abs] at hd' hb'
    change ‖test R x * φ s x‖ ≤ _ ∧ ‖test R x * ψ s x‖ ≤ _ ∧
      ‖deriv (deriv (fun w => test R w * φ s w)) x‖ ≤ _
    rw [second_mul hf (h.smooth s)]
    simp only [Real.norm_eq_abs,abs_mul]
    change |deriv (deriv (φ s)) x| ≤ A at hj
    have h₄ := mul_le_of_le_one_left (abs_nonneg _) ht |>.trans hk
    have h₀ := mul_le_of_le_one_left (abs_nonneg _) ht |>.trans hh
    have h₁ := mul_le_mul hb' hi (abs_nonneg _) hB
    have h₂ := mul_le_mul hd' hh (abs_nonneg _) hD
    have h₃ := mul_le_of_le_one_left (abs_nonneg _) ht |>.trans hj
    refine ⟨by nlinarith, ?_, ?_⟩
    · nlinarith
    · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ((abs_add_le _ _).trans ?_))
      · rw [abs_mul, abs_mul]; exact add_le_add h₂ h₁
      · rw [abs_mul, abs_mul]; exact add_le_add h₁ h₃


end Unified.Local16.WeakTime
