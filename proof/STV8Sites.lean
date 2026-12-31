import STV8Estimate
import Unified.L15Boundary.TrialSites
/-! Keep the finite-stage existence input explicit. The deterministic
estimates and the joint limit are separately derived here. -/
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

open SHEUnified.PairFive.Separate
variable {ρ α γ : ℝ}

def PhysicalSites (α γ ρ : ℝ) : Prop :=
  ∀ μ : State, μ ≠ 0 → ∀ r β H q : ℝ, ∀ h : Schedule (power α γ) ρ r β H q,
    (α = 2 → ∃ b A : ℝ, 0 < b ∧ 0 < A ∧
      WhiteSites.{v,w} γ (power α γ) β H q b A h.qlarge μ) ∧
    (∀ j : Stable.Index, α = j.val → ∃ b A : ℝ, 0 < b ∧ 0 < A ∧
      MarkSites.{v,w} j γ (power α γ) β H q b A h.qlarge μ)


theorem experiments (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hρ : ReturnExponent.{z} α γ ρ)
    (growth : OrderedGrowth.{0,z} α γ ρ) (sites : PhysicalSites.{v,w} α γ ρ) :
    Experiments.{v,w,v} α γ ρ := by
  intro μ hm r β H q h
  have strict : scaling α γ + ρ < 1 := by
    change power α γ + ρ < 1
    linarith [h.rho_lt,h.strict]
  obtain ⟨whiteSite,markSite⟩ := sites μ hm r β H q h
  constructor
  · intro eq
    obtain ⟨b,A,hb,hA,t⟩ := whiteSite eq
    subst α
    have ad : RootAux.Admissible 2 γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
    exact ⟨b,A,hb,hA,white_estimate ad hρ strict hb hA h.gap growth,
      (white_supply_iff_sites hg hm).mpr t⟩
  · intro j eq
    obtain ⟨b,A,hb,hA,t⟩ := markSite j eq
    subst α
    have ad : RootAux.Admissible j.val γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
    exact ⟨b,A,hb,hA,marked_estimate j ad hρ strict hb hA h.gap growth,
      (mark_supply_iff_sites hg hm).mpr t⟩

universe t

theorem same_driver_of_sites (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hρ : ReturnExponent.{z} α γ ρ) (strict : scaling α γ + ρ < 1)
    (growth : OrderedGrowth.{0,z} α γ ρ) (sites : PhysicalSites.{v,w} α γ ρ) :
    SameDriver.{t} α γ :=
  same_driver ha hg strict (experiments ha hg hρ growth sites)

end DS5.Success.V8
#print axioms DS5.Success.V8.experiments
#print axioms DS5.Success.V8.same_driver_of_sites
