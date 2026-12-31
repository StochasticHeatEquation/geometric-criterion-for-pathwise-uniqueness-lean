import Unified.Local16.ZoomTail
import Mathlib.Analysis.Calculus.Deriv.Support

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal ContDiff
noncomputable section
namespace Unified.Local16.Control

variable {L M : ℝ} {μ : FiniteMeasure ℝ}

variable {f : ℝ → ℝ}

theorem zoom_envelope (hf : IsTest f) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x, |f x| + |deriv f x| + |deriv (deriv f) x| ≤
      b * heatKernel (128/3) x := by
  have h₁ := (hf.1.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have h₂ := (h₁.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  let G := fun x => |f x| + |deriv f x| + |deriv (deriv f) x|
  have hc : Continuous G := (hf.1.continuous.abs.add h₁.continuous.abs).add h₂.continuous.abs
  have hs : HasCompactSupport G := (hf.2.abs.add hf.2.deriv.abs).add hf.2.deriv.deriv.abs
  have hr : (0:ℝ) < 128/3 := by norm_num
  have hi := (continuous_heatKernel hr).inv₀ (fun x => (heatKernel_pos hr x).ne')
  have hk : HasCompactSupport (fun x => G x * (heatKernel (128/3) x)⁻¹) := hs.mul_right
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuous (hc.mul hi)
  refine ⟨max b 0,le_max_right ..,fun x => (div_le_iff₀ (heatKernel_pos hr x)).mp ?_⟩
  rw [div_eq_mul_inv]
  exact (le_abs_self _).trans ((hb x).trans (le_max_left ..))

theorem zoom_derivatives (hf : IsTest f) :
    ∃ H : ℝ, 0 ≤ H ∧ (∀ x, |deriv f x| ≤ H) ∧ (∀ x, |deriv (deriv f) x| ≤ H) := by
  obtain ⟨b,hb,h⟩ := zoom_envelope hf
  have hu (x) := (h x).trans (mul_le_mul_of_nonneg_left
    (heatKernel_le_at_zero (by norm_num : (0:ℝ) < 128/3) x) hb)
  refine ⟨b * heatKernel (128/3) 0,mul_nonneg hb (heatKernel_nonneg _ 0),?_,?_⟩
  · intro x
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))).trans (hu x)
  · intro x
    exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (hu x)

theorem zoom_potential (hf : IsTest f) (hM : 1 ≤ M) :
    ∃ A : ℝ → ℝ, IsTest A ∧ (∀ x, |A x| ≤ Real.log M) ∧
      ∀ x ∈ tsupport f, A x = Real.log M := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport f) from hf.2).isBounded.exists_norm_le
  obtain ⟨R,hR⟩ := exists_nat_gt B
  refine ⟨fun x => Clock.test R x * Real.log M,
    ⟨(Clock.test_smooth R).1.mul contDiff_const,(Clock.test_smooth R).2.mul_right⟩,?_,?_⟩
  · intro x
    rw [abs_mul,abs_of_nonneg (Clock.test_nonneg R x),abs_of_nonneg (Real.log_nonneg hM)]
    exact mul_le_of_le_one_left (Real.log_nonneg hM) Clock.bump.le_one
  · intro x hx
    have h : |x| ≤ R := (hB x hx).trans hR.le
    simp only [Clock.test_core h,one_mul]

end Unified.Local16.Control
