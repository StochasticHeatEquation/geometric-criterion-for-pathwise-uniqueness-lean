import Unified.Theory01.ZoomQuadratic
import SheTheorem.HeatDerivatives
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Filter Topology SheTheorem Unified.Gaussian
open scoped ContDiff
noncomputable section
namespace Unified.Theory01

namespace ZoomPhysical

/-- The compact tests admit any positive reference variance. -/
theorem compact_bound {f : ℝ → ℝ} (hf : IsTest f) {w : ℝ} (hw : 0 < w) :
    ∃ K : ℝ, ∀ x, |f x| + |deriv f x| + |deriv (deriv f) x| ≤ K * heatKernel w x := by
  have h₁ := (hf.1.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have h₂ := (h₁.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  let g := fun x => |f x| + |deriv f x| + |deriv (deriv f) x|
  have hc : Continuous g := (hf.1.continuous.abs.add h₁.continuous.abs).add h₂.continuous.abs
  have hs : HasCompactSupport g := (hf.2.abs.add hf.2.deriv.abs).add hf.2.deriv.deriv.abs
  have hm : HasCompactSupport (fun x => g x * (heatKernel w x)⁻¹) := hs.mul_right
  obtain ⟨K,hK⟩ := hm.exists_bound_of_continuous
    (hc.mul ((continuous_heatKernel hw).inv₀ fun x => (heatKernel_pos hw x).ne'))
  refine ⟨K,fun x => (div_le_iff₀ (heatKernel_pos hw x)).mp ?_⟩
  rw [div_eq_mul_inv]
  exact (le_abs_self _).trans (hK x)

/-- Exact absolute derivative sum for a signed multiple of the spatial heat kernel. -/
theorem heat_sum {t : ℝ} (ht : 0 < t) (c x : ℝ) :
    let f := fun y => c * heatKernel t y
    |f x| + |deriv f x| + |deriv (deriv f) x| =
      |c| * ((1 + |-(x/t)| + |x^2/t^2 - 1/t|) * heatKernel t x) := by
  have hd : deriv (fun y => c * heatKernel t y) = fun y => c * kernelD t y :=
    funext fun y => ((hasDerivAt_heatKernel ht y).const_mul c).deriv
  dsimp only
  rw [hd, ((hasDerivAt_kernelD ht x).const_mul c).deriv]
  simp only [kernelD,kernelDD,abs_mul,abs_of_nonneg (heatKernel_nonneg t x)]
  ring

theorem heat_bound {t w : ℝ} (ht : 0 < t) (hw : t < w) (c : ℝ) :
    let f := fun x => c * heatKernel t x
    ContDiff ℝ ∞ f ∧ ∃ K : ℝ, ∀ x,
      |f x| + |deriv f x| + |deriv (deriv f) x| ≤ K * heatKernel w x := by
  obtain ⟨K,_,hk⟩ := quadratic_heat ht hw
  let A := 1 + 2/t + 1/t^2
  refine ⟨?_, |c| * (A * K), fun x => ?_⟩
  · simp only [heatKernel, ite_eq_left ht]
    fun_prop
  · refine (heat_sum ht c x).trans_le ?_
    rw [mul_assoc |c|,mul_assoc A]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    refine (mul_le_mul_of_nonneg_right (quadratic_coeff ht x)
      (heatKernel_nonneg t x)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk x) (show 0 ≤ A by unfold A; positivity)

theorem envelope {b : ℝ} (hb : 0 < b) (hu : b < 1/16) {f : ℝ → ℝ}
    (hf : ZoomPhysical b f) :
    ContDiff ℝ ∞ f ∧ ∃ K : ℝ, ∀ x,
      |f x| + |deriv f x| + |deriv (deriv f) x| ≤ K * heatKernel (32/3) x := by
  rcases hf with h | ⟨c,rfl⟩
  · exact ⟨h.1,compact_bound h (by norm_num)⟩
  have ht : 128*b < 8 := by linarith
  exact heat_bound (by positivity) (ht.trans (by norm_num)) c

end ZoomPhysical

/-- Common D = 32 input for the last short control. In particular the constant
is chosen before the free-segment state and works also for an empty family. -/
theorem zoom_physical_envelope {ι : Type*} [Finite ι] {b : ℝ}
    (hb : 0 < b) (hu : b < 1/16)
    (f : ι → ℝ → ℝ) (hf : ∀ i, ZoomPhysical b (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ i, ContDiff ℝ ∞ (f i)) ∧
      ∀ i x, |f i x| + |deriv (f i) x| + |deriv (deriv (f i)) x| ≤
        C * heatKernel (32/3) x := by
  have h (i) := (hf i).envelope hb hu
  choose K hK using fun i => (h i).2
  obtain ⟨C,hC⟩ := (Set.finite_range K).bddAbove
  refine ⟨max C 0,le_max_right ..,fun i => (h i).1,fun i x => (hK i x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((hC (mem_range_self i)).trans (le_max_left ..))
    (heatKernel_nonneg _ _)

end Unified.Theory01
