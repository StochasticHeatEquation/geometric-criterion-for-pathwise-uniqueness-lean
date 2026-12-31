import Unified.Theory07.ConditionalLoss
import Unified.Theory07.ConditionalLoss

open MeasureTheory ProbabilityTheory Set Filter Real Unified.Theory07.Killing
open scoped NNReal Topology
namespace Group01Cross

theorem brownian_killing_loss_exact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    {X : Ω → ℝ} {π₀ : Measure ℝ} {J : ℕ} {C₄ K q u : ℝ}
    (hq : 2 < q) (hC : 0 ≤ C₄)
    (h : IsBrownianReal W P) (hx : HasLaw X π₀ P)
    (hi : Integrable (fun x => x^4) π₀) (hm : (∫ x, x^4 ∂π₀) ≤ C₄*s J ^ 2)
    (hK : 0 < K) (hu₀ : 0 ≤ u) (hu : u ≤ 1 - s J) :
    (J = 0 → failure X W J u K q = ∅) ∧
    NullMeasurableSet (failure X W J u K q) P ∧
    P.real (failure X W J u K q) ≤
      16*(1+C₄)/K^4 * s J ^ (2 - 4/q) +
        ∑ i ∈ Finset.Icc 1 J, 4*exp (-(K^2)*s i ^ (2/q-1)/16) ∧
    (1 ≤ J → (⋃ i ∈ Finset.Icc 1 J, stage J i u) = {t : ℝ≥0 | (t : ℝ) ≤ u}) ∧
    TendstoUniformly (fun k j => lossBound j k q (1+C₄)) (fun _ => 0) atTop := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact failure_zero X W u K q
  · exact Unified.Theory07.Killing.brownian_killing_loss (C := 1+C₄) h hx hi
      (hm.trans (mul_le_mul_of_nonneg_right (by linarith : C₄ ≤ 1+C₄) (sq_nonneg _))) hK hq hu

theorem brownian_killing_loss_uniform {q C₄ ε : ℝ}
    (hq : 2 < q) (hC : 0 ≤ C₄) (hε : 0 < ε) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ J : ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 - s J →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {W : ℝ≥0 → Ω → ℝ} {X : Ω → ℝ} {π₀ : Measure ℝ},
        IsBrownianReal W P → HasLaw X π₀ P → Integrable (fun x => x^4) π₀ →
        (∫ x, x^4 ∂π₀) ≤ C₄*s J ^ 2 → P.real (failure X W J u K q) < ε := by
  obtain ⟨K₀,h₀,ht⟩ := uniform_threshold hq (by linarith : 0 ≤ 1+C₄) hε
  refine ⟨K₀,h₀,?_⟩
  intro K hK J u hu₀ hu Ω m P hp W X π₀ h hx hi hm
  have b := brownian_killing_loss_exact hq hC h hx hi hm (by linarith : 0 < K) hu₀ hu
  exact lt_of_le_of_lt b.2.2.1 (ht K hK J)

#print axioms brownian_killing_loss_exact
#print axioms brownian_killing_loss_uniform
end Group01Cross

#check Group01Cross.brownian_killing_loss_exact
#check Group01Cross.brownian_killing_loss_uniform
