import Unified.Theory01.ZoomFocusPreimage
import Unified.Theory07.ZoomFinalWindow
import Unified.Local16.StableFirstFreeKernel
import Unified.Theory10.ZoomThree
import Unified.Local17.WeakWitness
import Unified.Local17.KernelScale
import Unified.Local17.ShortHits

open MeasureTheory ProbabilityTheory Set SheTheorem Unified.Gaussian Unified.Shift
open Unified.Local16.Control Unified.Local17.Physical
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory01.Control

variable {γ L b : ℝ}

/-- At each initial measure, including zero, the semigroup row belongs to
the very kernel used by the two probability estimates. -/
theorem stable_kernel_row (a : Stable.Index) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (μ : FM) (t u : ℝ≥0) :
    jumpKernel.{0} (b := a) hγ (t+u) μ =
      (jumpKernel.{0} (b := a) hγ t μ).bind (jumpKernel.{0} (b := a) hγ u) :=
  ((actual_states (jump_actual_zero_universe (a := a) hγ)).2.1 μ).2.1 t u

/-- The last window fixes the probes before the amplification gain is
chosen. Its cap is exactly the one supplied by the first and free segments.
All durations and the lower bound are common to the entire starting box. -/
theorem stable_physical_window (a : Stable.Index) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hb : 0 < b) (hu : b < 1/16) (hL : 0 < L) (hne : (zoomBox L).Nonempty)
    (μ : FM) (hμ : μ ≠ 0) {m : ℕ} (f : Fin m → ℝ → ℝ) (hf : ∀ j, ZoomPhysical b (f j))
    (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ zoomBox L, ENNReal.ofReal c ≤
      jumpKernel.{0} (b := a) hγ (1-b).toNNReal ξ
        {ν | ∀ j, |pair ν (f j) - pair μ (f j)| < ε j} := by
  let markov : ∀ t, IsMarkovKernel (jumpKernel.{0} (b := a) hγ t) :=
    atStart.markov (actual_states (jump_actual_zero_universe (a := a) hγ)).1
  obtain ⟨hO,n,ψ,d,_,hψ,_,last⟩ :=
    Theory07.zoom_final_window_kernel a hγ hb hu μ hμ f hf ε hε
  obtain ⟨M,_,hc,hE,δ₀,h₀,first⟩ := (stable_first_free_kernel a hγ hL hne hψ d).exists
  let M₂ := freeCap (8*(1+L)) M
  refine Theory10.ZoomTime.positive (K := jumpKernel.{0} (b := a) hγ)
    (box := zoomBox L) (start := id) (b := b) ⟨hb,hu⟩ h₀
    (fun ξ _ => stable_kernel_row a hγ ξ) hO ?_
  intro s hs
  obtain ⟨_,p,hp,bound⟩ := first s hs
  exact ⟨freeTarget ψ d M₂,hE,fun t ht => ⟨p,hp,bound t ht⟩,last M₂ hc⟩

/-- Fixed-scale access to every nonzero target, also when the only
coordinate of the neighborhood is the heat reading. -/
theorem stable_three_segment_access (a : Stable.Index) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hb : 0 < b) (hu : b < 1/16) :
    zoomAccess (jumpKernel.{0} (b := a) hγ) (powerIndex a.val γ) b := by
  apply zoom_access_of_physical _ _ hb
  intro L hL hne μ hμ m f hf δ hδ
  exact stable_physical_window a hγ hb hu hL hne μ hμ f hf (fun _ => δ) (fun _ => hδ)

/-- Uniform return to one larger box on the whole closed scale interval. -/
theorem stable_short_hits (a : Stable.Index) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hb : 0 < b) (hu : b < 1/16) :
    shortHits (jumpKernel.{0} (b := a) hγ) (powerIndex a.val γ) b := by
  have actual := jump_actual_zero_universe (a := a) hγ
  have starts := (actual_states actual).1
  have z := actual_scaling actual
  have ck := (state_interface starts (stable_kernel_row a hγ) z).2.2.1
  exact short_hits_of_access starts (scale_law z ck) ⟨hb,hu.trans (by norm_num : (1:ℝ)/16 < 1)⟩
    (stable_three_segment_access a hγ hb hu)

end Unified.Theory01.Control
