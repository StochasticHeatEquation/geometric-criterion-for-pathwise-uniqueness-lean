import Unified.L15Boundary.FromSupply

/-! Separation at the same spectral parameter. Inputs quantify only
over nonzero starts and feasible schedules. Nonuniqueness in the strict
range is not extended to the threshold by this argument. -/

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

def SameDriver (α γ : ℝ) : Prop :=
  ∀ μ : State, μ ≠ 0 →
    (α = 2 → WhiteSeparation.{t} γ μ ∧ ¬ Gaussian.PathwiseUnique.{t} γ μ) ∧
    (∀ j : Stable.Index, α = j.val →
      JumpSeparation.{t} j γ μ ∧ ¬ JumpPathwiseUnique.{t} j γ μ)

def Experiments (α γ ρ : ℝ) : Prop :=
  ∀ μ : State, μ ≠ 0 → ∀ r β H q : ℝ, ∀ h : Schedule (power α γ) ρ r β H q,
    (α = 2 → ∃ b A : ℝ, 0 < b ∧ 0 < A ∧
      PhysicalGrowth WhiteEstimate γ b A (power α γ) H ∧
      WhiteSupply.{u,w,v} γ (power α γ) β H q b A h.qlarge μ) ∧
    (∀ j : Stable.Index, α = j.val → ∃ b A : ℝ, 0 < b ∧ 0 < A ∧
      PhysicalGrowth (MarkEstimate j) γ b A (power α γ) H ∧
      MarkSupply.{u,w,v} j γ (power α γ) β H q b A h.qlarge μ)

theorem same_driver {α γ ρ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (strict : power α γ + ρ < 1)
    (supply : Experiments.{u,w,v} α γ ρ) : SameDriver.{t} α γ := by
  obtain ⟨r,β,H,q,h⟩ := (exists_schedule_iff ha hg).mpr strict
  intro μ nz
  obtain ⟨white,mark⟩ := supply μ nz r β H q h
  constructor
  · intro eq
    obtain ⟨b,A,hb,hA,growth,run⟩ := white eq
    have g : 1/(2:ℝ) ≤ γ ∧ γ < 1 := eq ▸ hg
    have e : power α γ = power 2 γ := by rw [eq]
    exact white_separate g e h.gap h.product hb hA growth run
  · intro j eq
    obtain ⟨b,A,hb,hA,growth,run⟩ := mark j eq
    have g : 1/j.val ≤ γ ∧ γ < 1 := eq ▸ hg
    have e : power α γ = power j.val γ := by rw [eq]
    exact mark_separate j g e h.gap h.product hb hA growth run

end SHEUnified.PairFive.Separate
