import Unified.Laplace30.WindowActual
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

/-- The December PDF uses the closed unit interval. The frozen V8
definition uses the open ball. Positive-time prices are identical. -/
def closedModified (H ε x : ℝ) :=
  (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) x + ε * heatKernel H x

theorem price_closed_modified {K : Terminal} {T : ℝ≥0} {r : Regularization α}
    (ht : 0 < T) (hs : SchemeTerminal.{u} r γ T K) (H ε : ℝ) :
    value K (closedModified H ε) = value K (modified H ε) := by
  funext μ
  apply integral_congr_ae
  filter_upwards [(hs.mean ht).null_transfer (no_join_mass 1) μ] with η hη
  have e : obs (closedModified H ε) η = obs (modified H ε) η := by
    apply integral_congr_ae
    filter_upwards [hη] with x hx
    have eq : x ∈ Icc (-1:ℝ) 1 ↔ x ∈ Metric.ball (0:ℝ) 1 := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,mem_Icc,← abs_le,lt_iff_le_and_ne]
      exact ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
    by_cases h : x ∈ Icc (-1:ℝ) 1
    · simp [closedModified,modified,windowOne,windowTest,h,eq.mp h]
    · simp [closedModified,modified,windowOne,windowTest,h,mt eq.mpr h]
  rw [payoff,payoff,e]

theorem visit_closed_near (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (read : StableNear.{u} α γ) (bridge : UnitHalf.{u} α γ) :
    ∃ b ξ R : ℝ, 0 < b ∧ 0 < ξ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ → Icc (-R) R ⊆ r.D →
      ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 → b * mass ν ≤ delta K (closedModified H ε) μ ν := by
  obtain ⟨b,ξ,R,hb,hξ,hR,h⟩ := visit_read_near (C₂:=C₂) ha hg hH read bridge
  refine ⟨b,ξ,R,hb,hξ,hR,?_⟩
  intro r hx hr K hs μ ν hμ hν hz ε he
  rw [delta,price_closed_modified zero_lt_one hs H ε]
  exact h r hx hr K hs μ ν hμ hν hz ε he

end Unified.Laplace30.Coarse
