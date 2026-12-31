import SHEUnified.StoppedCorrelation
import SHEUnified.R3.Compensation

open MeasureTheory ProbabilityTheory Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal

namespace SHEUnified

/-- Keep the raw record for the compensator and use its positive restriction
for association. Both refer to the same stopped family. -/
theorem source_correlation {D : Finset ℤ} (L : Model D) {T : ℝ≥0} (hT : 0 < T)
    (f : ℤ → ℝ) (hf : ∀ i ∈ D, 0 ≤ f i)
    (C : Unified.Theory13.Stops (Source.law D (fullIntensity L T)) (Source.history D)
      T D L.l L.α L.ε L.κ L.e f (Source.noise D))
    (init : ∀ n, ∀ᵐ ω ∂Source.law D (fullIntensity L T), ∀ i ∈ D, C.x n (0,ω) i = f i)
    (coord : ∀ n, ∀ᵐ ω ∂Source.law D (fullIntensity L T), (T : WithTop ℝ≥0) < C.τ n ω →
      Coordinates L T (Source.noise D) (C.τ n) (C.x n) (C.u n) ω) :
    let P := Source.law D (fullIntensity L T)
    ∃ Y : Source.Space D → ℤ → ℝ, Measurable Y ∧ (∀ ω i, 0 ≤ Y ω i) ∧
      (∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < C.τ n ω → ∀ i ∈ D,
        Y ω i = C.x n (T,ω) i) ∧
      Integrable (fun ω => mass L (Y ω)) P ∧
      (∫ ω, mass L (Y ω) ∂P) ≤ mass L f ∧
      ∀ x y : ℤ → ℝ, (∀ i ∈ D, 0 ≤ x i) → (∀ i ∈ D, 0 ≤ y i) →
        0 ≤ covariance (fun ω => laplace L x (Y ω)) (fun ω => laplace L y (Y ω)) P ∧
        (∫ ω, laplace L x (Y ω) ∂P) * (∫ ω, laplace L y (Y ω) ∂P) ≤
          ∫ ω, laplace L (x+y) (Y ω) ∂P := by
  letI : StandardBorelSpace (Source.Space D) := Source.space_standard D
  exact stopped_correlation (F := Source.history D) L hT f hf (Source.noise D)
    (Source.restricted L T) (R3.source_compensator L T) C init coord

end SHEUnified
