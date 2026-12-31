import DS5V10Physical
import Unified.L15Boundary.WitnessRadius
import Unified.L15Boundary.FiniteExperiments

/-! Apply the original weak SchemePath growth theorem. In both branches
the growth constants are quantified before the choice of a regularization,
space, start and pair. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Couple Unified.Stable Unified.Theory07.Killing
open DS5.Grid DS5.Detection DS5.Ordered
noncomputable section
namespace SHEUnified.PairFive.Separate
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v t
open Unified.Local16
open SHEUnified.BoundaryFive
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512

open SHEUnified.DC30
variable {α γ β r ρ H q d A : ℝ}

/-- The incoming exponent in UnitGain's application is exactly the
one used by the boundary theorem, by definitional equality. -/
theorem common_height : growthHeightExponent α γ = power α γ := rfl

theorem physical_growth_of_gain (_ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (params : Schedule (power α γ) ρ r β H q)
    (gain : UnitGain.{0} α γ) (hd : 0 < d) (hA : 0 < A) :
    (α = 2 → PhysicalGrowth WhiteEstimate γ d A (power α γ) H) ∧
    (∀ j : Stable.Index, α = j.val →
      PhysicalGrowth (MarkEstimate j) γ d A (power α γ) H) := by
  have gap : power α γ + ρ < 1 := by linarith only [params.rho_lt,params.strict]
  constructor
  · intro eq
    subst α
    exact DS5.V10.white_growth hg.1 hg.2 gap hd hA params.gap gain
  · intro j eq
    subst α
    exact DS5.V10.mark_growth (j:=j) hg.1 hg.2 gap hd hA params.gap gain

theorem growth_at_paper (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    {K : Local17.Physical.Law} {Φ : State → ℝ} {G : Measure ℝ → ℝ}
    (paper : Group12.PaperWitness.{v} α γ K ρ Φ G)
    (params : Schedule (power α γ) ρ r β H q)
    (gain : UnitGain.{0} α γ) :
    K = (selectSpectrum ha hg).kernel ∧ ρ = rhoOf ha hg ∧
    (3-α)/(α*(1-γ)) - 1 < dimensionOf ha hg ∧
    (∀ d A : ℝ, 0 < d → 0 < A →
      (α = 2 → PhysicalGrowth WhiteEstimate γ d A (power α γ) H) ∧
      (∀ j : Stable.Index, α = j.val →
        PhysicalGrowth (MarkEstimate j) γ d A (power α γ) H)) := by
  obtain ⟨eq,hr⟩ := match_paper ha hg paper
  refine ⟨eq,hr,(real_grid_iff ha hg).mp ?_,fun _ _ =>
    physical_growth_of_gain ha hg params gain⟩
  exact ⟨r,β,H,q,hr ▸ params⟩

end SHEUnified.PairFive.Separate
