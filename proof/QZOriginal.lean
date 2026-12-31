import QZPaper

/-! The original wider estimate at the literal physical zoom and exponent. -/
noncomputable section
open MeasureTheory SheTheorem Set CriticalGeometry
open scoped NNReal
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex)
open SHEUnified.Group12 (PaperWitness)
universe v
variable {K : Law} {α γ ρ : ℝ} {H : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}

/-- The theorem uses a single spectral witness at the universe of the original
solution. The constants precede all choices of solution, position and times. -/
theorem zoom_weight_original (w : PaperWitness.{v} α γ K ρ H G)
    (μ : FiniteMeasure ℝ) (hm : μ ≠ 0) (a b D : ℝ)
    (ha : 0 < a) (hab : a < b) (hD : 128 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type v) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete Q]
        (X : Paths.Process Ω) (u : Paths.Field Ω),
        ((∃ W : WhiteNoise Q F, Gaussian.WeakSolution W γ μ X u ∧ α = 2) ∨
          (∃ (ι : Stable.Index) (N : Stable.MarkedPRM ι Q F),
            Stable.LocalWeakSolution N γ μ X u ∧ α = ι.val)) →
        ∀ T ∈ Icc a b, ∀ h : ℝ, 0 < h → h ≤ T → ∀ x : ℝ,
          let zoomAt := fun o : Ω => zoomState (X (T-h).toNNReal o) h (powerIndex α γ) x
          let f := fun o =>
            (∫ y, heatKernel D y ∂(zoomAt o : Measure ℝ)) ^ (1/4 : ℝ) *
            (1 + ∫ y, heatKernel 1 y ∂(zoomAt o : Measure ℝ)) ^ (-8 : ℝ)
          Integrable f Q ∧ (∫ o, f o ∂Q) ≤ C * h^ρ := by
  obtain ⟨C,hC,out⟩ := zoom_from_paper w hm a b D ha hab hD
  refine ⟨C,hC,?_⟩
  intro Ω m Q pr F rc cp X u solution
  apply out Ω Q F X u
  rcases solution with ⟨W,H,rfl⟩ | ⟨ι,N,H,rfl⟩
  · exact .inl ⟨W,H,rfl,(w.2.1 _ (Local17.Physical.white_actual_law.{v} H.admissible)).symm⟩
  exact .inr ⟨ι,N,H,rfl,(w.2.1 _ (Local17.Physical.jump_actual_law.{v}
    (a:=ι) H.admissible)).symm⟩

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.zoom_weight_original
