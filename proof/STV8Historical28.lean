import STV8Both28
import L18A28Historical

/-! The two ordinary-law success conclusions at the original return exponent. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong Unified.Theory07.Killing
open SHEClosed.Joint (scaling)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
set_option maxHeartbeats 1500000
universe v w z
variable {α γ ρ c C H q : ℝ}

open G23.JointLaw (WhiteData MarkedData)
theorem estimate28 : OrderedGrowthEstimate.{v,z} α γ ρ :=
  estimate28_of_dual L18Link19.Delivery.original_dual

theorem white_success28
    (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hρ : ReturnExponent.{z} 2 γ ρ) (hstrict : scaling 2 γ + ρ < 1)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling 2 γ + 1/2 < H) :
    (∀ ξ : ℝ, 0 < ξ → ∃ (L : Measure WhiteData) (_ : IsProbabilityMeasure L)
      (f : Reader WhiteData), ordinaryWhite γ ξ univ L f ∧ WhiteRestart.{v} L f) ∧
    ConditionalBounds.{v,w} (ordinaryWhite γ) 2 γ c C H q :=
  white_of_dual28 L18Link19.Delivery.original_dual hg hg' hρ hstrict hc hC hq hH

theorem marked_success28
    (a : Stable.Index) (hg : 1/a.val ≤ γ) (hg' : γ < 1)
    (hρ : ReturnExponent.{z} a.val γ ρ) (hstrict : scaling a.val γ + ρ < 1)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling a.val γ + 1/2 < H) :
    (∀ (ξ : ℝ) (U : Set ℝ), 0 < ξ → OrdConnected U → Bornology.IsBounded U →
      ∃ (L : Measure MarkedData) (_ : IsProbabilityMeasure L)
        (f : Reader MarkedData), ordinaryMarked a γ ξ U L f ∧ MarkedRestart.{v} a L f) ∧
    ConditionalBounds.{v,w} (ordinaryMarked a γ) a.val γ c C H q :=
  marked_of_dual28 L18Link19.Delivery.original_dual a hg hg' hρ hstrict hc hC hq hH

end DS5.Success.V8
