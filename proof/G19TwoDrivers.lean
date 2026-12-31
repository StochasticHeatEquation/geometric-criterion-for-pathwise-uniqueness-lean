import G19Transfer
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {J : Filtration ℝ≥0 l} {p : Λ → Ω}
    {a : Stable.Index} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {U : Paths.Process Ω} {u : Paths.Field Ω}


variable [F.IsComplete P] [F.IsRightContinuous]

theorem white_start {W : WhiteNoise P F} (h : Gaussian.WeakSolution W γ μ U u) :
    ∃ W' B : WhiteNoise (twice P) (productF P F), whitePair W' B ∧
      (∀ A, W'.value A = W.value A ∘ first P) ∧
      (∀ A, B.value A = W.value A ∘ second P) ∧
      Gaussian.WeakSolution W' γ μ (process (first P) U) (Inclusion.field (first P) u) := by
  obtain ⟨W',B,hW,hB,p⟩ := white_copy W
  exact ⟨W',B,p,hW,hB,retained_white (first_retains P F) hW h⟩

theorem marked_start {D : MarkedPRM a P F} (h : Stable.LocalWeakSolution D γ μ U u) :
    ∃ D' B : MarkedPRM a (twice P) (productF P F), markedPair D' B ∧
      D'.N = D.N ∘ first P ∧ B.N = D.N ∘ second P ∧
      (∀ A, D'.count A = D.count A ∘ first P) ∧
      (∀ A, B.count A = D.count A ∘ second P) ∧
      Stable.LocalWeakSolution D' γ μ (process (first P) U) (Inclusion.field (first P) u) := by
  obtain ⟨D',B,hD,hB,h1,h2,p⟩ := marked_copy D
  exact ⟨D',B,p,hD,hB,h1,h2,retained_marked (first_retains P F) hD h⟩

end SHEUnified.Group19.Triangle
end
