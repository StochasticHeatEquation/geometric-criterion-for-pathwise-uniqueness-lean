import DotLocalizedAdapter
import DotLocalizedActual

/-! Original same-noise pairs. Only the three analytic predecessors are conditional. -/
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

universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]

/-- A single threshold works on every physical realization in this
universe, for all regularized starts and all ordered pairs on one input. -/
theorem white_localized (N₀ : WhiteNoise P F) (d : Data)
    (adm : RootAux.Admissible 2 d.γ)
    (analytic : ∀ (ρ : Fixed 2 → Measure WhiteData) [∀ b, IsProbabilityMeasure (ρ b)]
      (f : Fixed 2 → Reader WhiteData),
      (∀ b, ∃ (K : Laws WhiteData) (_ : IsMarkovKernel K),
        RepresentsFamily (WhiteLaw.{0} b.regular d.γ) (ρ b) K (f b)) →
      Predecessors d ρ f) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ), 8 ≤ R ∧ 0 < ε ∧ 0 < c ∧
      ∀ S : Set Query, S.Finite → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
      ∀ b : Fixed 2, smallAt n b → ∀ t ∈ S, ∀ μ ν : State,
        avg d.H μ ≤ d.C → ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → 0 < ν.mass → ν.mass ≤ 1 →
        ∀ {Ξ : Type w} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
          {G : Filtration ℝ≥0 m'} [G.IsComplete Q] [G.IsRightContinuous]
          (N : WhiteNoise Q G) {Y X : Paths.Process Ξ} {y x : Paths.Field Ξ},
          WhitePath N b.scheme d.γ μ Y y → WhitePath N b.scheme d.γ (μ+ν) X x →
          c * (ν.mass:ℝ) - δ ≤ ∫ ω, payoff t R ε (Y t.v ω,X t.v ω) ∂Q := by
  let p := tuning d
  refine ⟨p.R,p.ε,p.slope,p.hr,p.he,p.slope_pos,?_⟩
  intro S hs δ hd
  choose ρ hρ K hK f hh using fun b : Fixed 2 => white_flow N₀ b.regular adm
  let : ∀ b, IsProbabilityMeasure (ρ b) := hρ
  have hin := analytic ρ f (fun b => ⟨K b,hK b,(hh b).1⟩)
  have flow : ∀ b, Flow (ρ b) (f b) := fun b => (hh b).2.1
  have heat : ∀ b, MeanHeat (ρ b) (f b) := fun b => (hh b).2.2.1
  have ordinary := Inputs.target.{0,w} (hin.inputs flow heat) flow heat p S hs δ hd
  obtain ⟨n,hn⟩ := eventually_regular.mp ordinary
  refine ⟨n,?_⟩
  intro b hb t ht μ ν hc hν hz hz' Ξ m' Q hQ G hG hG' N Y X y x hY hX
  have law := (hh b).2.2.2.2 N (μ,μ+ν) hY hX t.v
  have my : Measurable (Y t.v) := hY.data.adapted.measurable
  have mx : Measurable (X t.v) := hX.data.adapted.measurable
  exact hn b hb t ht μ ν hc hν hz hz' _ (my.prodMk mx) law

/-- A single threshold works on every physical realization in this
universe, for all regularized starts and all ordered pairs on one input. -/
theorem marked_localized {α : Stable.Index} (N₀ : Stable.MarkedPRM α P F) (d : Data)
    (adm : RootAux.Admissible α.val d.γ)
    (analytic : ∀ (ρ : Fixed α.val → Measure MarkedData) [∀ b, IsProbabilityMeasure (ρ b)]
      (f : Fixed α.val → Reader MarkedData),
      (∀ b, ∃ (K : Laws MarkedData) (_ : IsMarkovKernel K),
        RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular d.γ) (ρ b) K (f b)) →
      Predecessors d ρ f) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ), 8 ≤ R ∧ 0 < ε ∧ 0 < c ∧
      ∀ S : Set Query, S.Finite → ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
      ∀ b : Fixed α.val, smallAt n b → ∀ t ∈ S, ∀ μ ν : State,
        avg d.H μ ≤ d.C → ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → 0 < ν.mass → ν.mass ≤ 1 →
        ∀ {Ξ : Type w} [m' : MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
          {G : Filtration ℝ≥0 m'} [G.IsComplete Q] [G.IsRightContinuous]
          (N : Stable.MarkedPRM α Q G) {Y X : Paths.Process Ξ} {y x : Paths.Field Ξ},
          MarkedPath N b.scheme d.γ μ Y y → MarkedPath N b.scheme d.γ (μ+ν) X x →
          c * (ν.mass:ℝ) - δ ≤ ∫ ω, payoff t R ε (Y t.v ω,X t.v ω) ∂Q := by
  let p := tuning d
  refine ⟨p.R,p.ε,p.slope,p.hr,p.he,p.slope_pos,?_⟩
  intro S hs δ hd
  choose ρ hρ K hK f hh using fun b : Fixed α.val => marked_flow N₀ b.regular adm
  let : ∀ b, IsProbabilityMeasure (ρ b) := hρ
  have hin := analytic ρ f (fun b => ⟨K b,hK b,(hh b).1⟩)
  have flow : ∀ b, Flow (ρ b) (f b) := fun b => (hh b).2.1
  have heat : ∀ b, MeanHeat (ρ b) (f b) := fun b => (hh b).2.2.1
  have ordinary := Inputs.target.{0,w} (hin.inputs flow heat) flow heat p S hs δ hd
  obtain ⟨n,hn⟩ := eventually_regular.mp ordinary
  refine ⟨n,?_⟩
  intro b hb t ht μ ν hc hν hz hz' Ξ m' Q hQ G hG hG' N Y X y x hY hX
  have law := (hh b).2.2.2.2 N (μ,μ+ν) hY hX t.v
  have my : Measurable (Y t.v) := hY.data.adapted.measurable
  have mx : Measurable (X t.v) := hX.data.adapted.measurable
  exact hn b hb t ht μ ν hc hν hz hz' _ (my.prodMk mx) law

end DotIntegrals.Localized
end
