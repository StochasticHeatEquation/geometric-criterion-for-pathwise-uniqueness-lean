import CMStableSampleEquation

/-! Constants are selected before the scale, location, label, initial
state and regularization. The input numbers are the uniform estimates
for the ordinary sample and the short backward tests. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Gate

open DotCM.Mix (budget budget_exists outputBound profileBudget profile_threshold)
open SHEUnified.Group11
variable {α : Index} {γ q k b₀ D C θ c m₀ M₀ : ℝ}

theorem probability_constants (b₀ k C D θ : ℝ) (hc : 0 < c) (hq : 1 < q) (price L : ℝ≥0∞) :
    ∃ U δ A B ε p R : ℝ, 1 ≤ U ∧
      budget c (outputBound price L) q δ A B ε p R ∧ profileBudget b₀ k C q D θ / U^q ≤ ε := by
  have h0 : 0 ≤ outputBound price L := le_max_of_le_left ENNReal.toReal_nonneg
  obtain ⟨δ,A,B,ε,p,R,h⟩ := budget_exists hc h0 hq
  obtain ⟨U,hU,hcap⟩ := profile_threshold (b:=b₀) (k:=k) (C:=C) (K:=D) (r:=θ)
    h.2.2.2.1 (zero_lt_one.trans hq)
  exact ⟨U,δ,A,B,ε,p,R,hU,h,hcap⟩

theorem marked_constants (α : Index) (b₀ k C D θ : ℝ) (hc : 1 < c)
    (hm : 0 < m₀) (hM : 0 ≤ M₀) (hg : 0 < γ) (hq : 1 < q) :
    ∃ ξ₀ R U δ A B ε p : ℝ,
      0 < ξ₀ ∧ 0 < R ∧ 1 ≤ U ∧ 0 < δ ∧ 0 < A ∧ 0 < B ∧ 0 < ε ∧ 0 < p ∧
      (∀ ξ ∈ Icc 0 ξ₀, R^(1-γ)*ξ^γ + R^(1-q)*M₀ ≤ m₀/2) ∧
      (let L := ENNReal.ofReal ((c-1)^q*(1+M₀))
       let d := outputBound (Pair.price 1 α.val γ q (Pair.jumpK α q)) L
       δ + (A^(q-1))⁻¹*d + A/B*d + A*ε + A*p ≤ (m₀/2)/(R^(1-γ)/gain α c)) ∧
      profileBudget b₀ k C q D θ / U^q ≤ ε := by
  obtain ⟨R,ξ₀,m,L,hR,hξ,h₁,_,e₁,e₂,hcost⟩ := uniform_source_cost α hc hm hM hg hq
  obtain ⟨U,δ,A,B,ε,p,_,hU,⟨hδ,hA,hB,hε,hp,_,hbudget,_⟩,hcap⟩ :=
    probability_constants b₀ k C D θ h₁ hq (Pair.price 1 α.val γ q (Pair.jumpK α q))
      (ENNReal.ofReal L)
  rw [e₁,e₂] at hbudget
  exact ⟨ξ₀,R,U,δ,A,B,ε,p,hξ,hR,hU,hδ,hA,hB,hε,hp,hcost,hbudget,hcap⟩

end DotCM.Gate
#check @DotCM.Gate.probability_constants
#print axioms DotCM.Gate.probability_constants
#check @DotCM.Gate.marked_constants
#print axioms DotCM.Gate.marked_constants
