import Unified.Gain37.Endpoint
import OB28LocalUnitPass

/-! This file is elaborated against the actual unmodified GrowthV12 object.
No copy of the UnitGain declaration occurs in the gain producer. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
namespace Unified.Gain37
open Local16 Local17.Physical SHEUnified.DC30
universe u
variable {α γ ρ : ℝ}

theorem unit_endpoint : UnitGain.{u} α γ = Endpoint.{u} α γ := rfl

theorem receive (supply : powerIndex α γ + ρ < 1 → Endpoint.{u} α γ) :
    growthHeightExponent α γ + ρ < 1 → UnitGain.{u} α γ := supply

#check @unit_endpoint
#print axioms unit_endpoint
#check @receive
#print axioms receive
#check @ordered_growth_of_log_gain
#print axioms ordered_growth_of_log_gain
#print UnitGain
#print Endpoint
#check fun {α γ ρ c C H ε : ℝ} (ok : RootAux.Admissible α γ)
    (supply : powerIndex α γ + ρ < 1 → Endpoint.{u} α γ)
    (hk : growthHeightExponent α γ + ρ < 1)
    (hc : 0 < c) (hC : c < C) (hH : growthHeightExponent α γ + 1/2 < H)
    (he : 0 < ε) =>
  ordered_growth_of_log_gain ok.lower ok.upper ok.power ok.sub hk hc hC hH he
    (receive supply)
end Unified.Gain37
