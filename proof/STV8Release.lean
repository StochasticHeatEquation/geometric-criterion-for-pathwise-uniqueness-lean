import STV8Literal
import STV8Physical
import STV8Pull
import DS5GateActualWhite09
import DS5GateActualMarked09
/-! The literal success transfer and its physical detection applications.
Only ordered growth is an unresolved predecessor of the transfer. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

open SHEUnified.BoundaryFive (SomeReturn)
variable {α γ ρ c C q H : ℝ}

/-- Use exactly the existential exponent of the original definition.
The deterministic ordered-growth premise is left open. -/
theorem success_transfer_literal (hg : 1/α ≤ γ ∧ γ < 1)
    (hρ : SomeReturn.{z} α γ ρ) (strict : scaling α γ + ρ < 1)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling α γ + 1/2 < H)
    (growth : OrderedGrowth.{0,z} α γ ρ) :
    (α = 2 →
      (∀ ξ : ℝ, 0 < ξ → ∃ (L : Measure WhiteData) (_ : IsProbabilityMeasure L)
        (f : Reader WhiteData), whiteMaps γ ξ univ L f ∧ WhiteRestart.{v} L f) ∧
      ConditionalBounds.{v,w} (whiteMaps γ) 2 γ c C H q) ∧
    (∀ a : Stable.Index, α = a.val →
      (∀ (ξ : ℝ) (U : Set ℝ), 0 < ξ → OrdConnected U → Bornology.IsBounded U →
        ∃ (L : Measure MarkedData) (_ : IsProbabilityMeasure L)
          (f : Reader MarkedData), markMaps a γ ξ U L f ∧ MarkedRestart.{v} a L f) ∧
      ConditionalBounds.{v,w} (markMaps a γ) a.val γ c C H q) := by
  have hr := return_iff.mpr hρ
  constructor
  · intro e
    subst α
    exact white hg.1 hg.2 hr strict hc hC hq hH growth
  · intro a e
    subst α
    exact marked a hg.1 hg.2 hr strict hc hC hq hH growth

end DS5.Success.V8
#print axioms DS5.Success.V8.success_transfer_literal
