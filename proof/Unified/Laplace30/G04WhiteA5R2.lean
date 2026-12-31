import Unified.Laplace30.G04WhiteA4R2

/-! A1--A5, source-only. Gaussian branch of V8
continuum-decreasing-correlation. Actual original same-driver paths.
No new finite Dynkin, cutoff or semigroup premise. Pending Lean replay. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace Unified.Laplace30.DualOrder
open Local16 (SchemePath)
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12.DC30 (Tests)
universe u

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {W : WhiteNoise P F}
    {b : Fixed 2} {γ : ℝ} {T : ℝ≥0} {U : State → Paths.Process Ω}

/-- A5: the complete physical read, stated with the actual difference
measure, the backward heat factor and the original law. The established
decreasing Borel extension is stronger than the original continuous
test request and also retains the integrability of the weighted gap. -/
theorem white_original_correlation_read_R2 (a : Admissible 2 γ) (ht : 0 < T)
    {μ ν : State} {X Y : Paths.Process Ω} {v w : Paths.Field Ω}
    (hx : SchemePath (.white W) b.scheme γ (μ+ν) X v)
    (hy : SchemePath (.white W) b.scheme γ μ Y w)
    (g : ℝ → ℝ) (mg : Measurable g) (ng : ∀ x, 0 ≤ g x)
    (bg : ∃ C, ∀ x, g x ≤ C)
    (ψ : State → ℝ) (mψ : Measurable ψ) (nψ : ∀ η, 0 ≤ ψ η)
    (bψ : ∃ C, ∀ η, ψ η ≤ C) (dψ : downTest ψ) :
    Integrable (fun ω => (∫ z, g z ∂((X T ω).toMeasure - (Y T ω).toMeasure))
      * ψ (Y T ω)) P ∧
    (∫ ω, (∫ z, g z ∂((X T ω).toMeasure - (Y T ω).toMeasure))
      * ψ (Y T ω) ∂P) ≤
      (∫ z, (∫ s, heatKernel T (z-s) * g s) ∂ν.toMeasure) *
        ∫ ω, ψ (Y T ω) ∂P := by
  have h := ordinary_order a hx hy ht (white_continuous_original_R2 a ht hx hy)
  have hb := h g mg ng bg ψ mψ nψ bψ dψ
  rw [heat_flip] at hb
  exact hb

end Unified.Laplace30.DualOrder
#print axioms Unified.Laplace30.DualOrder.white_original_correlation_read_R2
