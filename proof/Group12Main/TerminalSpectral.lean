import Group12Main.TerminalJoint
/- Two independent options for the strict range. No conditions remain
   at the equality endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open scoped NNReal ENNReal
namespace SHEUnified.Group12
universe v

theorem spectral_via_terminal {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1)
    (strict : 1/α < γ → Terminal.Criterion α γ) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b := by
  rcases hg.1.eq_or_lt with h|h
  · subst γ
    exact equality_witness ha
  have e := strict h
  obtain ⟨K,ρ,H,G,hw⟩ := spectral_from_local_survival.{v} ha hg
    (fun _ a => Terminal.local_from_stages a e (by constructor <;> norm_num))
  exact ⟨K,ρ,H,G,hw,fun _ hb => ZoomBridge.Literal.paper_of_local hw.1 hb
    (Terminal.local_from_stages hw.1 e hb)⟩

end SHEUnified.Group12
end
#print axioms SHEUnified.Group12.spectral_via_terminal
