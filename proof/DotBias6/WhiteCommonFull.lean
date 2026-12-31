import DotBias6.WhiteMassChange
import DotBias6.StrongInput
import Unified.Local16.StrongRegularInput

/- Actual common input. Both initial measures are read with the same measurable map.
The deterministic-time restart is a path identity under the mass tilt. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Real
open scoped NNReal ENNReal ProbabilityTheory Topology
open SheTheorem Unified Unified.Local16 Unified.Stable Unified.Stable.Laplace
open Unified.Local16.Strong
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (Regular WhiteData MarkedData whiteRecord)
open Group17.StableArray (fullArray futureArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace DotBias6
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance L28v3_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
universe w
variable {γ : ℝ}

theorem white_common_full (b : Fixed 2) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ) (f : Reader WhiteData),
      Measurable f ∧ WhiteRestart.{w} ρ f ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F),
        MeasurePreserving (whiteRecord W) P ρ ∧
        ∀ μ ν : State, ν.toMeasure ≤ μ.toMeasure → ∀ d : ℝ, 0 < d →
        (μ.mass : ℝ) - (ν.mass : ℝ) = d → ∀ T : ℝ≥0,
        let X := track (onInput f μ (whiteRecord W))
        let Y := track (onInput f ν (whiteRecord W))
        let u := leftDensity X
        let v := leftDensity Y
        let Z := ratio X Y d
        let Q := Bias.law P Z T
        WhitePath W b.scheme γ μ X u ∧ WhitePath W b.scheme γ ν Y v ∧
        (∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure) ∧
        (∀ r : ℝ≥0, ∀ᵐ z ∂Q, ∀ t,
          X (r+t) z = (f (X r z,futureWhite W r z)).val t ∧
          Y (r+t) z = (f (Y r z,futureWhite W r z)).val t) ∧
        WhiteMassChange W b.A b.ξ γ d X Y u v T := by
  obtain ⟨ρ,hρ,f,hf,hs,hr⟩ := white_common_change.{w} b hγ
  refine ⟨ρ,hρ,f,hf,hs,?_⟩
  intro Ω m P hP F hc ht W
  obtain ⟨hp,hr'⟩ := hr W
  refine ⟨hp,?_⟩
  intro μ ν hord d hd he T X Y u v Z Q
  obtain ⟨hx,hy,ho,hrestart,_⟩ := hr' μ ν hord d hd he T
  exact ⟨hx,hy,ho,hrestart,white_mass_change (A:=b.A) (hξ:=b.pos)
    (hI:=b.interval) (hB:=b.bounded) (hFull:=b.full) hx hy ho hd he T⟩

#print axioms white_common_full
end DotBias6
