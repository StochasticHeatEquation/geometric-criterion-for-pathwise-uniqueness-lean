import Unified.Poisson
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory11

/-- The observable portion of the finite-window API of Theory14.Events.
Only finite-intensity windows and the constant true gate are needed. -/
def Observations {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} (N : MarkedPRM α μ F) : Prop :=
  ∀ (t : ℝ≥0) (A : Window α), (∀ p ∈ A.carrier, p.1 ≤ t) →
    ∀ (σ ρ : Ω → ℝ≥0), IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) →
      IsStoppingTime F (fun ω => (ρ ω : WithTop ℝ≥0)) →
      ∃ W : Ω → List Point, (∀ n : ℕ, Measurable[F t] (fun ω => (W ω)[n]?.getD 0)) ∧
        ∀ᵐ ω ∂μ, (W ω).Pairwise (fun p q => p.1 < q.1) ∧
          (∀ p, p ∈ W ω ↔ p ∈ A.carrier ∧ p.1 ∈ Ioc (σ ω) (ρ ω) ∧ 1 ≤ N.N ω {p}) ∧
          ∀ p ∈ W ω, N.N ω {p} = 1

end Unified.Theory11
