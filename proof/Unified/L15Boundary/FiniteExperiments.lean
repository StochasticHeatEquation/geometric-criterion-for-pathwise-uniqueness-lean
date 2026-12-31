import Unified.L15Boundary.TrialSites
import Unified.L15Boundary.DimensionThreshold

/-! The remaining hypotheses concern finite stages and deterministic growth.
The original joint limit is derived.  Separation still has a strict threshold. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels)
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Couple Unified.Stable Unified.Theory07.Killing
open DS5.Grid DS5.Detection DS5.Ordered
noncomputable section
namespace SHEUnified.PairFive.Separate
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v t
open Unified.Local16 DS5.Grid.AtTwoProof
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 512



variable {α γ ρ : ℝ}

def FiniteExperiments (α γ ρ : ℝ) : Prop :=
  ∀ μ : State, μ ≠ 0 → ∀ r β H q : ℝ, ∀ h : Schedule (power α γ) ρ r β H q,
    (α = 2 → ∃ b A : ℝ, 0 < b ∧ 0 < A ∧
      PhysicalGrowth WhiteEstimate γ b A (power α γ) H ∧
      WhiteSites.{u,w} γ (power α γ) β H q b A h.qlarge μ) ∧
    (∀ j : Stable.Index, α = j.val → ∃ b A : ℝ, 0 < b ∧ 0 < A ∧
      PhysicalGrowth (MarkEstimate j) γ b A (power α γ) H ∧
      MarkSites.{u,w} j γ (power α γ) β H q b A h.qlarge μ)

theorem finite_experiments_iff (hg : 1/α ≤ γ ∧ γ < 1) :
    FiniteExperiments.{u,w} α γ ρ ↔ Experiments.{u,w,u} α γ ρ := by
  constructor
  · intro finite μ hm r β H q h
    obtain ⟨white,jump⟩ := finite μ hm r β H q h
    constructor
    · intro eq
      obtain ⟨b,A,hb,hA,g,t⟩ := white eq
      have h2 : 1/(2:ℝ) ≤ γ ∧ γ < 1 := eq ▸ hg
      exact ⟨b,A,hb,hA,g,(white_supply_iff_sites h2 hm).mpr t⟩
    · intro j eq
      obtain ⟨b,A,hb,hA,g,t⟩ := jump j eq
      have hj : 1/j.val ≤ γ ∧ γ < 1 := eq ▸ hg
      exact ⟨b,A,hb,hA,g,(mark_supply_iff_sites hj hm).mpr t⟩
  · intro run μ hm r β H q h
    obtain ⟨white,jump⟩ := run μ hm r β H q h
    constructor
    · intro eq
      obtain ⟨b,A,hb,hA,g,t⟩ := white eq
      have h2 : 1/(2:ℝ) ≤ γ ∧ γ < 1 := eq ▸ hg
      exact ⟨b,A,hb,hA,g,(white_supply_iff_sites h2 hm).mp t⟩
    · intro j eq
      obtain ⟨b,A,hb,hA,g,t⟩ := jump j eq
      have hj : 1/j.val ≤ γ ∧ γ < 1 := eq ▸ hg
      exact ⟨b,A,hb,hA,g,(mark_supply_iff_sites hj hm).mp t⟩

theorem finite_same_driver (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (strict : power α γ + ρ < 1)
    (finite : FiniteExperiments.{u,w} α γ ρ) : SameDriver.{t} α γ :=
  same_driver ha hg strict ((finite_experiments_iff hg).mp finite)

open SHEUnified.BoundaryFive

theorem finite_at_dimension (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (strict : (3-α)/(α*(1-γ)) - 1 < dimensionOf ha hg)
    (finite : FiniteExperiments.{u,w} α γ (rhoOf ha hg)) : SameDriver.{t} α γ :=
  finite_same_driver ha hg ((separation_iff ha hg).mp strict) finite

end SHEUnified.PairFive.Separate
