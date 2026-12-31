import Unified.Laplace30.ConvergenceClosed
import Unified.Laplace30.VisitEndpoints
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

theorem convex_actual {K : Terminal} {T : ℝ≥0} {f : ℝ → ℝ} {L : ℝ}
    (ok : RootAux.Admissible α γ) (r : Regularization α) (ht : 0 < T)
    (hs : SchemeTerminal.{u} r γ T K) (hf : Test f L) :
    StartConvex (value K f) :=
  sides_convex ok (stable_sides_actual α γ) r ht hs hf

theorem visit_of_half (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (hH : 32 ≤ H)
    (bridge : UnitHalf.{u} α γ) :
    ∃ b : ℝ, 0 < b ∧
      ∀ r : Regularization α, ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 → b * mass ν ≤ delta K (modified H ε) μ ν := by
  obtain ⟨c,C,hc,hC,hbr⟩ := bridge
  obtain ⟨b,hb,hb'⟩ := first_visit_convex.{u} (C₂:=C₂) ha hg hH hc hC
  refine ⟨b,hb,?_⟩
  intro r K hs μ ν hμ hν hz ε he
  exact hb' r K hs (hbr r) μ ν hμ hν hz ε he
    (convex_actual ⟨ha.1,ha.2,hg.1,hg.2⟩ r zero_lt_one hs
      (modified_test (by linarith : 0 < H) he.1))

theorem visit_closed_of_half (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (hH : 32 ≤ H)
    (bridge : UnitHalf.{u} α γ) :
    ∃ b : ℝ, 0 < b ∧
      ∀ r : Regularization α, ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 → b * mass ν ≤ delta K (closedModified H ε) μ ν := by
  obtain ⟨b,hb,h⟩ := visit_of_half (C₂:=C₂) ha hg hH bridge
  refine ⟨b,hb,?_⟩
  intro r K hs μ ν hμ hν hz ε he
  rw [delta,price_closed_modified zero_lt_one hs H ε]
  exact h r K hs μ ν hμ hν hz ε he

theorem increment_of_formula_half {C₀ B : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    (formula : OrdinaryFormula.{u} α γ)
    (bridge : UniformBridge.{u} α γ) :
    let e := 2/(α-α*γ)
    ∃ b : ℝ, 0 < b ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ K : Terminal, SchemeTerminal.{u} r γ T K → ∀ μ π₀ : State,
      (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ → IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 →
      ∀ η z : ℝ, 0 < η → η ≤ 1 → η ≤ volume.real J → z ∈ Icc (0:ℝ) 1 → r.ξ ≤ η →
      Icc (-(3+Real.sqrt (24*e))) (3+Real.sqrt (24*e)) ⊆ r.D →
      b*z ≤ delta K (windowTest J η) μ (z.toNNReal • π₀) :=
  increment_all ha hg hH hC₀ hB (stable_sides_actual α γ) formula bridge

end Unified.Laplace30.Coarse
