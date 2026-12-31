import Actual.WeakExistence
import ZeroState
import Unified.Local16.ZoomFinalLaw

open MeasureTheory ProbabilityTheory Set Unified.Gaussian Unified.Stable Unified.Shift SheTheorem
open scoped ContDiff NNReal
noncomputable section
namespace Unified.Local16.Control

variable {n : ℕ} {χ : ℝ → ℝ} {ψ : Fin n → ℝ → ℝ} {η ε γ : ℝ}

open SHEClosed.Actual

/-- v8 zoom-access-proof, final short interval, in unscaled coordinates.
The bound is uniform over all qualifying states, including zero when allowed.
No joint choice of the underlying probability spaces enters the statement. -/
theorem zoom_final_kernel (a : Index) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (he : η ∈ Ioo (0:ℝ) 1) (hc : IsTest χ) (hc' : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, IsTest (ψ i)) (hp' : ∀ i x, ψ i x ∈ Icc (0:ℝ) 1)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (M₂ b : ℝ) (hb : 0 ≤ b) (m : ℕ)
    (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, δ < 1 ∧
      ∃ p : ℝ, 0 < p ∧ ∀ ξ ∈ freeTarget ψ d M₂, ∀ f : Fin m → ℝ → ℝ,
        (∀ i, ContDiff ℝ ∞ (f i)) →
        (∀ i x, |f i x| + |deriv (f i) x| + |deriv (deriv (f i)) x| ≤
          b * heatKernel (32/3) x) →
        let E := zoomFinalEvent (zoomFinalA η χ ψ d ξ) ξ f ε
        MeasurableSet E ∧ p ≤ (jumpKernel.{0} (b := a) hγ δ.toNNReal ξ).real E := by
  refine zoom_final_kernel_of_starts a hγ he hc hc' hp hp' d hd M₂ b hb m hε ?_ ?_
  · intro ξ hξ
    obtain ⟨Ω,mΩ,P,hP,F,hF,hr,D,X,u,sol⟩ :=
      Tight.stable_nonempty ξ a hξ hγ.1 hγ.2
    exact ⟨Ω,mΩ,P,hP,X,F,hF,hr,D,u,(jump_start_iff.mp sol).2⟩
  · exact CriticalGeometry.jumpStateZero (Tight.madeDriver a) hγ

end Unified.Local16.Control

#check Unified.Local16.Control.zoom_final_kernel
#print axioms Unified.Local16.Control.zoom_final_kernel
