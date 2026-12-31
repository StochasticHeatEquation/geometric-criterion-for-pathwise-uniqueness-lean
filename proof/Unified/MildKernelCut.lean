import Unified.MildKernel
import Unified.MildBasic
open Set Filter Topology
open scoped NNReal ContDiff
noncomputable section
namespace Unified.MildKernel
open Unified.Clock Unified.Mild

def cut (R : ℕ) (r y : ℝ) : Family := fun s x => test R x * φ r y s x
def cutDt (R : ℕ) (r y : ℝ) : Family := fun s x =>
  test R x * (-(1/2:ℝ) * deriv (deriv (φ r y s)) x)

theorem eventually_spaceDeriv (r y s x : ℝ) :
    ∀ᶠ R : ℕ in atTop, spaceDeriv (cut R r y) s x = deriv (deriv (φ r y s)) x := by
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop n] with R hR
  have hg : cut R r y s =ᶠ[𝓝 x] φ r y s := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hn)] with w hw
    exact (congrArg (· * φ r y s w) (test_core (hw.le.trans (Nat.cast_le.mpr hR)))).trans
      (one_mul _)
  exact hg.deriv.deriv.eq_of_nhds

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

private theorem second_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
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

theorem regular {T : ℝ≥0} {r : ℝ} (h : (T:ℝ) < r) (y : ℝ) :
    ∃ C, ∀ R, Regular T (cut R r y) (cutDt R r y) C := by
  obtain ⟨A,hA,ha⟩ := bounds h y
  obtain ⟨B,hB,hb⟩ := first_bound
  obtain ⟨D,hD,hd⟩ := test_second_bound
  refine ⟨D*A+B*A+(B*A+A),fun R => ?_⟩
  have hf := (test_smooth R).1
  have hf' := (hf.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have hf'' := (hf'.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have c₀ := hf.continuous.comp (continuous_snd (X := ℝ))
  have c₁ := hf'.continuous.comp (continuous_snd (X := ℝ))
  have c₂ := hf''.continuous.comp (continuous_snd (X := ℝ))
  have g₀ := continuousOn h y
  have g₁ := continuousOn_dx h y
  have g₂ := continuousOn_dxx h y
  refine ⟨by positivity, fun s _ => ⟨hf.mul (smooth r y s), (test_smooth R).2.mul_right⟩,
    fun s hs x => (time_deriv (hs.2.trans_lt h) y x).const_mul _, ?_, ?_, fun s hs x => ?_⟩
  · exact (((c₂.continuousOn.mul g₀).add (c₁.continuousOn.mul g₁)).add
      ((c₁.continuousOn.mul g₁).add (c₀.continuousOn.mul g₂))).congr
        (fun p _ => second_mul hf (smooth r y p.1) p.2)
  · exact c₀.continuousOn.mul (continuousOn_const.mul g₂)
  · obtain ⟨hh,hi,hj⟩ := ha s hs x
    have ht : |test R x| ≤ 1 := by rw [abs_of_nonneg (test_nonneg R x)]; exact bump.le_one
    have hd' : ‖deriv (deriv (test R)) x‖ ≤ D :=
      (hd R x).trans (div_le_self hD (one_le_pow₀ (by simp)))
    have hb' := hb R x
    rw [Real.norm_eq_abs] at hd' hb'
    unfold cutDt spaceDeriv cut
    rw [second_mul hf (smooth r y s)]
    simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have h₀ := mul_le_of_le_one_left (abs_nonneg _) ht |>.trans hh
    have h₁ := mul_le_mul hb' hi (abs_nonneg _) hB
    have h₂ := mul_le_mul hd' hh (abs_nonneg _) hD
    have h₃ := mul_le_of_le_one_left (abs_nonneg _) ht |>.trans hj
    refine ⟨by nlinarith, ?_, ?_⟩
    · nlinarith
    · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ((abs_add_le _ _).trans ?_))
      · rw [abs_mul, abs_mul]; exact add_le_add h₂ h₁
      · rw [abs_mul, abs_mul]; exact add_le_add h₁ h₃

end Unified.MildKernel
