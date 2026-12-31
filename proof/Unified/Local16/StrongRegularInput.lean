import Unified.Local16.StrongEveryActual

/- The coefficient is an arbitrary non-power element of the original
Scheme. The normalization below only unpacks its constructor. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance RegularInput_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open SheTheorem
open SHEUnified.Group22.PathReader (leftDensity)
open Couple (whitePast jumpPast)
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray futureArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
universe w
variable {γ : ℝ}

theorem regular_as_fixed {a : ℝ} (b : Regular a) : ∃ c : Fixed a, c.regular = b := by
  obtain ⟨b,hb⟩ := b
  cases b with
  | power => exact False.elim (hb rfl)
  | regularized ξ p A i m u => exact ⟨⟨ξ,p,A,i,m,u⟩,rfl⟩

/-- Disintegration identifies the jointly selected path itself at each
start. The exceptional set may depend on that start. -/
theorem reader_dirac {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    {sol : Family E} {ρ : Measure E} {K : Laws E} [IsMarkovKernel K] {f : Reader E}
    (hf : RepresentsFamily sol ρ K f) (μ : State) :
    (K μ).fst = ρ ∧
    ∀ᵐ a ∂ρ, (K μ).condKernel a = Measure.dirac (f (μ,a)) ∧
      K.condKernel (μ,a) = Measure.dirac (f (μ,a)) := by
  have hg : Measurable (fun a : E => f (μ,a)) := hf.measurable.comp measurable_prodMk_left
  have hl := hf.unique μ _ (hf.law μ)
  have hρ : (K μ).fst = ρ := by
    have hmap : Measurable (fun a : E => (a,f (μ,a))) := measurable_id.prodMk hg
    rw [← hl,Measure.fst,Measure.map_map measurable_fst hmap]
    exact Measure.map_id
  have h : K μ = (K μ).fst ⊗ₘ Kernel.deterministic (fun a => f (μ,a)) hg := by
    rw [Measure.compProd_deterministic,hρ]
    exact hl.symm
  have h₁ := eq_condKernel_of_measure_eq_compProd _ h
  have h₂ := Kernel.condKernel_apply_eq_condKernel K μ
  rw [Kernel.fst_apply] at h₂
  refine ⟨hρ,?_⟩
  rw [← hρ]
  filter_upwards [h₁,h₂] with a ha hb
  change K.condKernel (μ,a) = (K μ).condKernel a at hb
  exact ⟨ha.symm,hb.trans ha.symm⟩

theorem white_regular_input (b : Regular 2) (h : RootAux.Admissible 2 γ) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Laws WhiteData) (_ : IsMarkovKernel K) (f : Reader WhiteData),
      RepresentsFamily (WhiteLaw.{0} b γ) ρ K f ∧
      WhiteRestart.{w} ρ f ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F),
        MeasurePreserving (whiteRecord W) P ρ ∧
        ∀ μ : State,
        let X := track (onInput f μ (whiteRecord W))
        WhitePath W b.val γ μ X (leftDensity X) ∧
        (∀ t, Measurable[whitePast W t] (X t)) ∧
        (∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t, X (r+t) z = (f (X r z,futureWhite W r z)).val t) ∧
        (∀ {Y : Paths.Process Ω} {v : Paths.Field Ω}, WhitePath W b.val γ μ Y v →
          (∀ᵐ z ∂P, ∀ t, X t z = Y t z) ∧
          ∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t, Y (r+t) z = (f (Y r z,futureWhite W r z)).val t) ∧
        (∀ (ν : State), μ.toMeasure ≤ ν.toMeasure → ∀ᵐ z ∂P, ∀ t,
          (X t z).toMeasure ≤ ((f (ν,whiteRecord W z)).val t).toMeasure) := by
  obtain ⟨c,rfl⟩ := regular_as_fixed b
  exact white_on_every_input.{w} c h

theorem marked_regular_input (δ : Stable.Index) (b : Regular δ.val) (h : RootAux.Admissible δ.val γ) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Laws MarkedData) (_ : IsMarkovKernel K) (f : Reader MarkedData),
      RepresentsFamily (MarkedLaw.{0} (α:=δ) b γ) ρ K f ∧
      MarkedRestart.{w} δ ρ f ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (D : Stable.MarkedPRM δ P F),
        MeasurePreserving (fullArray D .all) P ρ ∧
        ∀ μ : State,
        let X := track (onInput f μ (fullArray D .all))
        MarkedPath D b.val γ μ X (leftDensity X) ∧
        (∀ t, Measurable[jumpPast D t] (X t)) ∧
        (∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t, X (r+t) z = (f (X r z,futureArray D r z)).val t) ∧
        (∀ {Y : Paths.Process Ω} {v : Paths.Field Ω}, MarkedPath D b.val γ μ Y v →
          (∀ᵐ z ∂P, ∀ t, X t z = Y t z) ∧
          ∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t, Y (r+t) z = (f (Y r z,futureArray D r z)).val t) ∧
        (∀ (ν : State), μ.toMeasure ≤ ν.toMeasure → ∀ᵐ z ∂P, ∀ t,
          (X t z).toMeasure ≤ ((f (ν,fullArray D .all z)).val t).toMeasure) := by
  obtain ⟨c,rfl⟩ := regular_as_fixed b
  exact marked_on_every_input.{w} δ c h

end Unified.Local16.Strong

#check @Unified.Local16.Strong.regular_as_fixed
#print axioms Unified.Local16.Strong.regular_as_fixed
#check @Unified.Local16.Strong.reader_dirac
#print axioms Unified.Local16.Strong.reader_dirac
#check @Unified.Local16.Strong.white_regular_input
#print axioms Unified.Local16.Strong.white_regular_input
#check @Unified.Local16.Strong.marked_regular_input
#print axioms Unified.Local16.Strong.marked_regular_input
