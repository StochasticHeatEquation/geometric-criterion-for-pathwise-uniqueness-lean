import Unified.Local20.UniformOffBoxInitialApplications
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18

/-! The exact manuscript weights and strict exterior, not just a named
abstract predicate. The quantifier ∀ε>0 ∃L₀ ∀L≥L₀ in the two direct
applications is the uniform vanishing assertion. -/
theorem initial_off_box_conclusion_literal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ₁ ξ₂ : Ω → FiniteMeasure ℝ) (E : Ω → ℝ) (C ε L₀ : ℝ) :
    InitialOffBoxConclusion P ξ₁ ξ₂ E C ε L₀ ↔
      ∀ᵐ w ∂P,
        max (E w) 0 ≤ C * (heatMoment (ξ₁ w) (256*402)^(1/4:ℝ) *
          (1+heatMoment (ξ₁ w) 1)^(-8:ℝ)) ∧
        max (E w) 0 ≤ C * (heatMoment (ξ₂ w) (256*402)^(1/4:ℝ) *
          (1+heatMoment (ξ₂ w) 1)^(-8:ℝ)) ∧
        ∀ L : ℝ, L₀ ≤ L →
          ((heatMoment (ξ₁ w) 1 < 1/L ∨ L < heatMoment (ξ₁ w) (256*402)) →
            max (E w) 0 ≤ ε * (heatMoment (ξ₁ w) (256*402)^(1/4:ℝ) *
          (1+heatMoment (ξ₁ w) 1)^(-8:ℝ))) ∧
          ((heatMoment (ξ₂ w) 1 < 1/L ∨ L < heatMoment (ξ₂ w) (256*402)) →
            max (E w) 0 ≤ ε * (heatMoment (ξ₂ w) (256*402)^(1/4:ℝ) *
          (1+heatMoment (ξ₂ w) 1)^(-8:ℝ))) := by
  simp only [InitialOffBoxConclusion,wide,inBox,heatMoment,not_and_or,not_le]

end Unified.Local18
#print axioms Unified.Local18.initial_off_box_conclusion_literal
