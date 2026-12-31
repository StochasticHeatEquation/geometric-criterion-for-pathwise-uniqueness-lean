import Unified.Theory07.ZoomFinalTest
import Unified.Theory01.ZoomEnvelope
import Unified.Local16.ZoomFinalKernel

open MeasureTheory Set Unified.Gaussian Unified.Stable Unified.Shift SheTheorem
open scoped NNReal
noncomputable section
namespace Unified.Theory07
open Unified.Theory01 Unified.Local16.Control

/-- Last window of zoom access in physical coordinates. The target is fixed
before the windows, budget, duration and free state. The positive lower
bound can depend on the duration but is uniform over the free states. -/
theorem zoom_final_window_kernel {γ b : ℝ} {m : ℕ}
    (a : Index) (hγ : 1/a.val ≤ γ ∧ γ < 1) (hb : 0 < b) (hu : b < 1/16)
    (μ : FiniteMeasure ℝ) (hμ : μ ≠ 0)
    (f : Fin m → ℝ → ℝ) (hf : ∀ j, ZoomPhysical b (f j))
    (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    let O := {ν : FiniteMeasure ℝ | ∀ j, |pair ν (f j) - pair μ (f j)| < ε j}
    MeasurableSet O ∧
      ∃ (n : ℕ) (ψ : Fin n → ℝ → ℝ) (d : Fin n → ℝ),
        0 < n ∧ (∀ i, Bright (ψ i)) ∧ (∀ i, 0 < d i) ∧
        ∀ M₂ : ℝ, 0 < M₂ → ∃ δ₁ : ℝ, 0 < δ₁ ∧
          ∀ u ∈ Ioo (0:ℝ) δ₁, ∃ q : ℝ, 0 < q ∧
            ∀ ξ ∈ freeTarget ψ d M₂, q ≤ (jumpKernel.{0} (b:=a) hγ u.toNNReal ξ).real O := by
  intro O
  obtain ⟨C,hC,hs,henv⟩ := zoom_physical_envelope hb hu f hf
  constructor
  · unfold O
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    have hj := zoomFinalEvent_meas (m := 1) (f := fun _ => f j) (fun _ => 0) μ
      (ε j) hC (fun _ => hs j) (fun _ => henv j)
    simpa [zoomFinalEvent] using hj
  obtain ⟨τ,hτ,_,n,ψ,d,hn,hψ,hr,hd,_,_,windows⟩ :=
    zoom_final_test_error hb hu μ hμ f hf ε hε
  refine ⟨n,ψ,d,hn,hψ,hd,?_⟩
  intro M₂ hM
  obtain ⟨R,η,χ,_,he,hχ,hcut,_,hit⟩ := windows M₂ hM
  obtain ⟨δ₁,hδ,control⟩ := zoom_final_kernel a hγ he hχ hcut.range
    (fun i => (hψ i).test) hr d hd M₂ C hC m hτ
  refine ⟨δ₁,hδ,?_⟩
  intro u hu'
  obtain ⟨_,q,hq,lower⟩ := control u hu'
  refine ⟨q,hq,?_⟩
  intro ξ hξ
  have sub : zoomFinalEvent (zoomFinalA η χ ψ d ξ) ξ f τ ⊆ O := (hit ξ hξ).2
  exact (lower ξ hξ f hs henv).2.trans (measureReal_mono sub)

end Unified.Theory07

#check Unified.Theory07.zoom_final_test_error
#print axioms Unified.Theory07.zoom_final_test_error
#check Unified.Theory01.zoom_physical_envelope
#print axioms Unified.Theory01.zoom_physical_envelope
#check Unified.Local16.Control.zoom_final_kernel
#print axioms Unified.Local16.Control.zoom_final_kernel
#check Unified.Theory07.zoom_final_window_kernel
#print axioms Unified.Theory07.zoom_final_window_kernel
