import Unified.Laplace30.VisitConvex
import Unified.Laplace30.ReaderGrid
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified.Local16 Unified.Local18 Unified.Local18.Focus Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 1550000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
open ShortTransfer
variable {α γ H C₂ : ℝ}

/-- Uniform half-level descent is the remaining analytic input at unit
time. Neither a lower exponential identity nor a mesh assumption
appears in the Gaussian case. -/
def UnitHalf (α γ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : Regularization α, BridgeHalf.{u} r γ 1 c C

theorem unit_half_of_descent
    (h : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : Regularization α,
      BridgeDescent.{u} r γ 1 c C) : UnitHalf.{u} α γ := by
  obtain ⟨c,C,hc,hC,g⟩ := h
  exact ⟨c,C,hc,hC,fun r => (g r).half⟩

theorem visit_read_near (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (read : StableNear.{u} α γ) (bridge : UnitHalf.{u} α γ) :
    ∃ b ξ R : ℝ, 0 < b ∧ 0 < ξ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ → Icc (-R) R ⊆ r.D →
      ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 → b * mass ν ≤ delta K (modified H ε) μ ν := by
  obtain ⟨c,C,hc,hC,hbr⟩ := bridge
  obtain ⟨b,hb,hb'⟩ := first_visit_convex.{u} (C₂:=C₂) ha hg hH hc hC
  obtain ⟨ξ,R,hξ,hR,cv⟩ := near_convex ⟨ha.1,ha.2,hg.1,hg.2⟩ read (T:=1) zero_lt_one
  refine ⟨b,ξ,R,hb,hξ,hR,?_⟩
  intro r hx hr K hs μ ν hμ hν hz ε he
  exact hb' r K hs (hbr r) μ ν hμ hν hz ε he
    (cv r hx hr K hs (modified_test (by linarith : 0 < H) he.1))

theorem visit_white (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) (hH : 32 ≤ H)
    (bridge : UnitHalf.{u} 2 γ) :
    ∃ b : ℝ, 0 < b ∧
      ∀ r : Regularization 2, ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 → b * mass ν ≤ delta K (modified H ε) μ ν := by
  obtain ⟨c,C,hc,hC,hbr⟩ := bridge
  obtain ⟨b,hb,hb'⟩ := first_visit_convex.{u} (C₂:=C₂) (by norm_num) hg hH hc hC
  refine ⟨b,hb,?_⟩
  intro r K hs μ ν hμ hν hz ε he
  exact hb' r K hs (hbr r) μ ν hμ hν hz ε he
    (white_convex ⟨by norm_num,le_rfl,hg.1,hg.2⟩ r zero_lt_one hs
      (modified_test (by linarith : 0 < H) he.1))

theorem reader_visit_near (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (read : StableNear.{u} α γ) (bridge : UnitHalf.{u} α γ) :
    ∃ b ξ R : ℝ, 0 < b ∧ 0 < ξ ∧ 0 < R ∧ ∀ B : Strong.Fixed α,
      atThreshold B ξ R → ∀ (E : Type) [MeasurableSpace E]
      (ρ : Measure E) (f : Strong.Reader E), Measurable f →
      SchemeTerminal.{u} (ofFixed B) γ 1 (readLaw ρ f 1) →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 →
      b * mass ν ≤ fullPrice ρ f 1 1 1 H ε μ - fullPrice ρ f 1 1 1 H ε (μ+ν) := by
  obtain ⟨b,ξ,R,hb,hξ,hR,h⟩ := visit_read_near (C₂:=C₂) ha hg hH read bridge
  refine ⟨b,ξ,R,hb,hξ,hR,?_⟩
  intro B hB E m ρ f mf hs μ ν hμ hν hz ε he
  have eq : value (readLaw ρ f 1) (modified H ε) = fullPrice ρ f 1 1 1 H ε :=
    funext (full_price_eq mf 1 zero_lt_one (show 0 < H by linarith) he.1 1)
  rw [←eq]
  exact h (ofFixed B) hB.1 hB.2 _ hs μ ν hμ hν hz ε he

end Unified.Laplace30.Coarse
