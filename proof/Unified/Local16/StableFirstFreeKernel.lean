import Unified.Local16.FreeActual

open MeasureTheory Set Filter Unified.Gaussian Unified.Shift Unified.Stable SHEClosed.Actual
open scoped NNReal
noncomputable section
namespace Unified.Local16.Control

/-- First input to the three-time kernel estimate of v8 zoom-access-proof.
Projection to the second observation retains the joint lower bound. -/
theorem stable_first_free_kernel {γ L : ℝ} {n : ℕ} {ψ : Fin n → ℝ → ℝ}
    (α : Index) (hγ : 1/α.val ≤ γ ∧ γ < 1) (hL : 0 < L)
    (hne : (zoomBox L).Nonempty) (hf : ∀ i, Bright (ψ i)) (d : Fin n → ℝ) :
    ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧ 0 < freeCap (8*(1+L)) M ∧
      MeasurableSet (freeTarget ψ d (freeCap (8*(1+L)) M)) ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s ∈ Ioo 0 δ₀, s < 1 ∧
        ∃ p : ℝ, 0 < p ∧ ∀ t : ℝ≥0, (t:ℝ) ∈ Icc (1/2:ℝ) 1 → ∀ ξ ∈ zoomBox L,
          p ≤ (jumpKernel.{0} (b := α) hγ (s.toNNReal+t) ξ).real
            (freeTarget ψ d (freeCap (8*(1+L)) M)) := by
  obtain ⟨_,hu⟩ := stable_first_free α hγ hL hne hf d
  filter_upwards [hu] with M hM
  obtain ⟨hm,hc,δ₀,h₀,hs⟩ := hM
  have hE := freeTarget_meas hf d (freeCap (8*(1+L)) M)
  refine ⟨hm,hc,hE,δ₀,h₀,fun s hsmall => ?_⟩
  obtain ⟨hlt,p,hp,h⟩ := hs s hsmall
  refine ⟨hlt,p,hp,fun t ht ξ hξ => ?_⟩
  have hn : ξ ≠ 0 := by
    rintro rfl
    exact (one_div_pos.mpr hL).not_ge (by simpa [pair,FiniteMeasure.toMeasure_zero] using hξ.1)
  obtain ⟨Ω,m,P,hP,F,hF,hr,D,X,u,sol⟩ := Tight.stable_nonempty ξ α hn hγ.1 hγ.2
  have hlaw := jump_from_state (jump_start_iff.mp sol).2 (s.toNNReal+t)
  have hx : Measurable (X (s.toNNReal+t)) := (sol.paths.adapted _).mono (F.le _) le_rfl
  rw [← hlaw,measureReal_def,Measure.map_apply hx hE]
  exact (h hξ sol.toSolution t ht).trans (measureReal_mono fun _ hw => hw.2)

end Unified.Local16.Control
