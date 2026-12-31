import Unified.Local16.StrongAmbientActual
import Unified.Local16.StrongV8Actual

/- The same Borel reader now supplies a path and predictable density on
every legal ambient white or marked input. There is no hypothesis of an
existing weak solution on the requested ambient space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance EveryActual_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩


open SheTheorem
open SHEUnified.Group22.PathReader (leftDensity)
open Couple (whitePast jumpPast)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray futureArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
universe w
variable {γ : ℝ}

theorem white_on_every_input (b : Fixed 2) (h : RootAux.Admissible 2 γ) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Laws WhiteData) (_ : IsMarkovKernel K) (f : Reader WhiteData),
      RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f ∧
      WhiteRestart.{w} ρ f ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F),
        MeasurePreserving (whiteRecord W) P ρ ∧
        ∀ μ : State,
        let X := track (onInput f μ (whiteRecord W))
        WhitePath W b.scheme γ μ X (leftDensity X) ∧
        (∀ t, Measurable[whitePast W t] (X t)) ∧
        (∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t, X (r+t) z = (f (X r z,futureWhite W r z)).val t) ∧
        (∀ {Y : Paths.Process Ω} {v : Paths.Field Ω}, WhitePath W b.scheme γ μ Y v →
          (∀ᵐ z ∂P, ∀ t, X t z = Y t z) ∧
          ∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t, Y (r+t) z = (f (Y r z,futureWhite W r z)).val t) ∧
        (∀ (ν : State), μ.toMeasure ≤ ν.toMeasure → ∀ᵐ z ∂P, ∀ t,
          (X t z).toMeasure ≤ ((f (ν,whiteRecord W z)).val t).toMeasure) := by
  obtain ⟨ρ,hρ,K,hK,f,hf,hs,ho⟩ := strong_regularization_white.{w} b h
  refine ⟨ρ,hρ,K,hK,f,hf,hs,?_⟩
  intro Ω m P hP F hF hR W
  have hx := fun μ => realize_white W μ (b:=b) h hf
  refine ⟨(ho (hx 0)).1,fun μ => ?_⟩
  obtain ⟨_,_,ht,hr,hu,hl⟩ := ho (hx μ)
  exact ⟨hx μ,ht,hr,fun {_ _} y => ⟨hu _ _ y,(ho y).2.2.2.1⟩,fun ν => hl ν _ _ (hx ν)⟩

theorem marked_on_every_input (δ : Stable.Index) (b : Fixed δ.val) (h : RootAux.Admissible δ.val γ) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Laws MarkedData) (_ : IsMarkovKernel K) (f : Reader MarkedData),
      RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f ∧
      MarkedRestart.{w} δ ρ f ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (D : Stable.MarkedPRM δ P F),
        MeasurePreserving (fullArray D .all) P ρ ∧
        ∀ μ : State,
        let X := track (onInput f μ (fullArray D .all))
        MarkedPath D b.scheme γ μ X (leftDensity X) ∧
        (∀ t, Measurable[jumpPast D t] (X t)) ∧
        (∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t, X (r+t) z = (f (X r z,futureArray D r z)).val t) ∧
        (∀ {Y : Paths.Process Ω} {v : Paths.Field Ω}, MarkedPath D b.scheme γ μ Y v →
          (∀ᵐ z ∂P, ∀ t, X t z = Y t z) ∧
          ∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t, Y (r+t) z = (f (Y r z,futureArray D r z)).val t) ∧
        (∀ (ν : State), μ.toMeasure ≤ ν.toMeasure → ∀ᵐ z ∂P, ∀ t,
          (X t z).toMeasure ≤ ((f (ν,fullArray D .all z)).val t).toMeasure) := by
  obtain ⟨ρ,hρ,K,hK,f,hf,hs,ho⟩ := strong_regularization_marked.{w} δ b h
  refine ⟨ρ,hρ,K,hK,f,hf,hs,?_⟩
  intro Ω m P hP F hF hR D
  have hx := fun μ => realize_marked D μ (b:=b) h hf
  refine ⟨(ho (hx 0)).1,fun μ => ?_⟩
  obtain ⟨_,_,ht,hr,hu,hl⟩ := ho (hx μ)
  exact ⟨hx μ,ht,hr,fun {_ _} y => ⟨hu _ _ y,(ho y).2.2.2.1⟩,fun ν => hl ν _ _ (hx ν)⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.white_on_every_input
#print axioms Unified.Local16.Strong.white_on_every_input
#check @Unified.Local16.Strong.marked_on_every_input
#print axioms Unified.Local16.Strong.marked_on_every_input
