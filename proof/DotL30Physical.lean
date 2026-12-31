import DotL30Inputs

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

open Unified.Local17.Physical (powerIndex)
open Unified.Laplace30 (SchemeTerminal ofFixed readLaw Passage22)
open Unified.Laplace30.Coarse (fullPrice windowPrice reader_lower reader_upper reader_short
  coarseRate coarseRate_pos LocalizedIto RawIto BridgeHalf raw_coarse_lower window_price_eq)
namespace Link30
universe u
variable {α γ H C₀ : ℝ} {E : Type} [MeasurableSpace E]


variable {Ω : Type u} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 m} [G.IsComplete Q] [G.IsRightContinuous]

theorem white_result (N₀ : WhiteNoise Q G)
    (ok : RootAux.Admissible 2 γ)
    (hH : horizon 1 γ ≤ H) (hC : 0 ≤ C₀)
    {c C : ℝ} (hc : 0 < c) (hC' : 0 < C)
    (bridge : Half.{u} 2 γ c C) (ito : LowerRoute.{u} 2 γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : Correlation (.white N₀) γ) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ), 8 ≤ R ∧ 0 < ε ∧ 0 < c ∧
      ∀ S : Set Query, S.Finite → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
      ∀ b : Fixed 2, smallAt n b → ∀ t ∈ S, ∀ μ ν : State,
        avg H μ ≤ C₀ → ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → 0 < ν.mass → ν.mass ≤ 1 →
        ∀ {Ξ : Type u} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
          {G : Filtration ℝ≥0 m'} [G.IsComplete Q] [G.IsRightContinuous]
          (N : WhiteNoise Q G) {Y X : Paths.Process Ξ} {y x : Paths.Field Ξ},
          WhitePath N b.scheme γ μ Y y → WhitePath N b.scheme γ (μ+ν) X x →
          c * (ν.mass:ℝ) - δ ≤ ∫ ω, payoff t R ε (Y t.v ω,X t.v ω) ∂Q := by
  obtain ⟨d,hγ,hH₁,hC₁,make⟩ := assemble ok hH hC hc hC' bridge ito pass
  subst γ H C₀
  apply white_localized N₀ d ok
  intro ρ hp f hf
  obtain ⟨hr,hw⟩ := white_inputs N₀ ok cor hf
  exact make _ ρ f hr hw

theorem marked_result {ι : Stable.Index} (N₀ : Stable.MarkedPRM ι Q G)
    (ok : RootAux.Admissible ι.val γ)
    (hH : horizon 1 γ ≤ H) (hC : 0 ≤ C₀)
    {c C : ℝ} (hc : 0 < c) (hC' : 0 < C)
    (bridge : Half.{u} ι.val γ c C) (ito : LowerRoute.{u} ι.val γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : Correlation (.marked N₀) γ) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ), 8 ≤ R ∧ 0 < ε ∧ 0 < c ∧
      ∀ S : Set Query, S.Finite → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
      ∀ b : Fixed ι.val, smallAt n b → ∀ t ∈ S, ∀ μ ν : State,
        avg H μ ≤ C₀ → ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → 0 < ν.mass → ν.mass ≤ 1 →
        ∀ {Ξ : Type u} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
          {G : Filtration ℝ≥0 m'} [G.IsComplete Q] [G.IsRightContinuous]
          (N : Stable.MarkedPRM ι Q G) {Y X : Paths.Process Ξ} {y x : Paths.Field Ξ},
          MarkedPath N b.scheme γ μ Y y → MarkedPath N b.scheme γ (μ+ν) X x →
          c * (ν.mass:ℝ) - δ ≤ ∫ ω, payoff t R ε (Y t.v ω,X t.v ω) ∂Q := by
  obtain ⟨d,hγ,hH₁,hC₁,make⟩ := assemble ok hH hC hc hC' bridge ito pass
  subst γ H C₀
  apply marked_localized N₀ d ok
  intro ρ hp f hf
  obtain ⟨hr,hw⟩ := marked_inputs N₀ ok cor hf
  exact make _ ρ f hr hw

end Link30
end DotIntegrals.Localized
end
