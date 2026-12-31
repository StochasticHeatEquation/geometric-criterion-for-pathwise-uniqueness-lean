import QZOriginal
import Unified.BridgeSolution

/-! The original wider estimate at the literal physical zoom and exponent. -/
noncomputable section
open MeasureTheory SheTheorem Set CriticalGeometry
open scoped NNReal
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex)
open SHEUnified.Group12 (PaperWitness)
universe v
variable {K : Law} {α γ ρ : ℝ} {H : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}

/-- Version for the full solution records with the original driving noises. -/
theorem zoom_weight_full_solution (w : PaperWitness.{v} α γ K ρ H G)
    (μ : FiniteMeasure ℝ) (hm : μ ≠ 0) (a b D : ℝ)
    (ha : 0 < a) (hab : a < b) (hD : 128 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type v) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete Q]
        (X : Paths.Process Ω) (u : Paths.Field Ω),
        ((∃ W : WhiteNoise Q F, Gaussian.Solution W γ μ X u ∧ α = 2) ∨
          (∃ (ι : Stable.Index) (N : Stable.MarkedPRM ι Q F),
            Stable.Solution N γ μ X u ∧ α = ι.val)) →
        ∀ T ∈ Icc a b, ∀ h : ℝ, 0 < h → h ≤ T → ∀ x : ℝ,
          let zoomAt := fun o : Ω => zoomState (X (T-h).toNNReal o) h (powerIndex α γ) x
          let f := fun o =>
            (∫ y, heatKernel D y ∂(zoomAt o : Measure ℝ)) ^ (1/4 : ℝ) *
            (1 + ∫ y, heatKernel 1 y ∂(zoomAt o : Measure ℝ)) ^ (-8 : ℝ)
          Integrable f Q ∧ (∫ o, f o ∂Q) ≤ C * h^ρ := by
  obtain ⟨C,hC,out⟩ := zoom_weight_original w μ hm a b D ha hab hD
  refine ⟨C,hC,?_⟩
  intro Ω m Q pr F rc cp X u solution
  apply out Ω Q F X u
  rcases solution with ⟨W,h,e⟩ | ⟨ι,N,h,e⟩
  · exact .inl ⟨W,h.weakSolution,e⟩
  exact .inr ⟨ι,N,h.toLocal.weakSolution,e⟩

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.zoom_weight_full_solution
