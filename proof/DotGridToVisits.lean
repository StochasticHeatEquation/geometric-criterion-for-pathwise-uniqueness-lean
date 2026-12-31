import DotL11ToVisits
import DotGridLimit

open Unified.Local16
open DotIntegrals.Localized (horizon)
open DotIntegrals.Localized.Link30 (Comparison)
open DotIntegrals.Localized.Link30.FixedGrid (UpperInput Stops PairInput grid_limit)
open scoped NNReal
noncomputable section
namespace Unified.VisitPair.L11
universe w
variable {α γ H : ℝ}

theorem fixed_grid_input (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H)
    (br : UpperInput.{w} α γ)
    (ito : Stops.{w} α γ)
    (pass : Comparison.{w} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : PairInput.{w} α γ) :
    ∀ C : ℝ, 0 < C → ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{w} α γ H C R ε B := by
  intro C _
  obtain ⟨R,ε,B,e,hR,hε,hB,h⟩ :=
    grid_limit (C₀:=C) ok hH br ito pass cor
  exact ⟨R,ε,B,hR,NNReal.coe_pos.mpr hε,hB,of_error e h⟩

end Unified.VisitPair.L11
end
