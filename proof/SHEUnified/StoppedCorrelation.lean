import Unified.Theory13.Horizon
import Unified.Theory14.StoppedBridge

open MeasureTheory ProbabilityTheory Unified.Theory14.Dual
open scoped NNReal ENNReal

namespace SHEUnified

/-- A single compatible stopped family provides both the integrable mass
and the terminal version used for every pair of Laplace tests. -/
theorem stopped_correlation {Ω : Type} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {D : Finset ℤ} (L : Model D) {T : ℝ≥0} (hT : 0 < T)
    (f : ℤ → ℝ) (hf : ∀ i ∈ D, 0 ≤ f i)
    (N : ℤ → Ω → Measure Raw) (H : SitePRM P L T (positive N))
    (hN : ∀ i ∈ D, Unified.Theory13.HasCompensator P F (Unified.Theory13.clock T)
      (L.κ.restrict (Set.Ici L.ε)) (N i))
    (C : Unified.Theory13.Stops P F T D L.l L.α L.ε L.κ L.e f N)
    (init : ∀ n, ∀ᵐ ω ∂P, ∀ i ∈ D, C.x n (0,ω) i = f i)
    (coord : ∀ n, ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < C.τ n ω →
      Coordinates L T N (C.τ n) (C.x n) (C.u n) ω) :
    ∃ Y : Ω → ℤ → ℝ, Measurable Y ∧ (∀ ω i, 0 ≤ Y ω i) ∧
      (∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < C.τ n ω → ∀ i ∈ D,
        Y ω i = C.x n (T,ω) i) ∧
      Integrable (fun ω => mass L (Y ω)) P ∧
      (∫ ω, mass L (Y ω) ∂P) ≤ mass L f ∧
      ∀ x y : ℤ → ℝ, (∀ i ∈ D, 0 ≤ x i) → (∀ i ∈ D, 0 ≤ y i) →
        0 ≤ covariance (fun ω => laplace L x (Y ω)) (fun ω => laplace L y (Y ω)) P ∧
        (∫ ω, laplace L x (Y ω) ∂P) * (∫ ω, laplace L y (Y ω) ∂P) ≤
          ∫ ω, laplace L (x+y) (Y ω) ∂P := by
  obtain ⟨_, _, Z, _, _, hi, hmean, hz⟩ :=
    Unified.Theory13.localize L.hl L.hα L.hε L.binary hf L.moment hN C
  have loc : Localized L P T f N C.τ C.x C.u Z := ⟨hi, hmean, hz⟩
  obtain ⟨Y, my, py, agree, _, integrable, bound, tests⟩ :=
    stopped_covariance (F := F) L hT f hf N H C.τ C.x C.u C.adapted
      (fun n ω t ht => (C.before n ω t ht).1) C.left C.changes C.consistent
      init coord Z loc
  exact ⟨Y, my, py, agree, integrable, bound, tests⟩

end SHEUnified
