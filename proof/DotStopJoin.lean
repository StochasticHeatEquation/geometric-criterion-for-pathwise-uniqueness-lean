import DotStopRoute
import DotGridToVisits
import Unified.Laplace30.FullBridge

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Laplace30 (ofFixed)
open Unified.Laplace30.Coarse (BridgeDescent RawIto LocalizedIto MartingaleIto)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {α γ H : ℝ}

/-- The selected identity can depend on the clock and regularization.
It is never chosen separately for each initial data pair. -/
def Input (α γ : ℝ) : Prop :=
  ∀ T : ℝ≥0, 1 ≤ T → T ≤ 2 → ∀ᶠ b in regularLimit α,
    LocalizedIto.{u} (ofFixed b) γ T ∨ RawIto.{u} (ofFixed b) γ T ∨
      MartingaleIto.{u} (ofFixed b) γ T ∨ CenteredInput.{u} (ofFixed b) γ T

theorem stops (ok : RootAux.Admissible α γ) (h : Input.{u} α γ) :
    Stops.{u} α γ := by
  intro T hT hT'
  filter_upwards [h T hT hT'] with b hb
  rcases hb with hi | hi | hi | hi
  · exact Or.inl hi
  · exact Or.inr hi
  · exact Or.inr hi.raw
  · exact Or.inr (raw ok hi)

theorem of_centered (h : ∀ T : ℝ≥0, 1 ≤ T → T ≤ 2 → ∀ᶠ b in regularLimit α,
    CenteredInput.{u} (ofFixed b) γ T) : Input.{u} α γ :=
  fun T hT hT' => (h T hT hT').mono fun _ hb => Or.inr (Or.inr (Or.inr hb))

def Descent (α γ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (b : Fixed α) (T : ℝ≥0), 1 ≤ T → T ≤ 2 → BridgeDescent.{u} (ofFixed b) γ T c C

theorem upper_input (h : Descent.{u} α γ) :
    UpperInput.{u} α γ := by
  obtain ⟨c,C,hc,hC,hd⟩ := h
  exact ⟨c,C,hc,hC,Or.inl (fun b T hT hT' => (hd b T hT hT').half)⟩

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop

namespace Unified.VisitPair.L11
open DotIntegrals.Localized (horizon)
open DotIntegrals.Localized.Link30 (Comparison)
open DotIntegrals.Localized.Link30.FixedGrid (PairInput UpperInput)
open DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {α γ H : ℝ}

theorem stopped_local_input (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H)
    (br : UpperInput.{u} α γ ∨ Descent.{u} α γ)
    (ito : Input.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : PairInput.{u} α γ) :
    ∀ C : ℝ, 0 < C → ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{u} α γ H C R ε B :=
  fixed_grid_input ok hH (br.elim id upper_input) (stops ok ito) pass cor

end Unified.VisitPair.L11
end
