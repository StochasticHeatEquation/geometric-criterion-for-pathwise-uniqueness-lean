import Unified.Local16.StrongSolutionsActual
import Unified.Local16.StrongRestartActual
import Unified.Local16.StrongOrderActual

/- One Borel reader and one noise law serve all starts, ordered pairs and
deterministic restart times. The null set can depend on the pair or the
cut. The original arbitrary ambient realization is kept in the conclusion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance V8Actual_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩


open SheTheorem
open Couple (whitePast jumpPast)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray futureArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
universe w
variable {γ : ℝ}

theorem strong_regularization_white (b : Fixed 2) (h : RootAux.Admissible 2 γ) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Laws WhiteData) (_ : IsMarkovKernel K) (f : Reader WhiteData),
      RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f ∧
      WhiteRestart.{w} ρ f ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {μ : State} {X : Paths.Process Ω} {u : Paths.Field Ω} {W : WhiteNoise P F},
        WhitePath W b.scheme γ μ X u →
          MeasurePreserving (whiteRecord W) P ρ ∧
          (∀ᵐ z ∂P, ∀ t, (f (μ,whiteRecord W z)).val t = X t z) ∧
          (∀ t, Measurable[whitePast W t] (fun z => (f (μ,whiteRecord W z)).val t)) ∧
          (∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t, X (r+t) z = (f (X r z,futureWhite W r z)).val t) ∧
          (∀ (Y : Paths.Process Ω) (v : Paths.Field Ω), WhitePath W b.scheme γ μ Y v →
            ∀ᵐ z ∂P, ∀ t, X t z = Y t z) ∧
          (∀ (ν : State) (Y : Paths.Process Ω) (v : Paths.Field Ω),
            WhitePath W b.scheme γ ν Y v → μ.toMeasure ≤ ν.toMeasure →
            ∀ᵐ z ∂P, ∀ t, (X t z).toMeasure ≤ (Y t z).toMeasure) := by
  obtain ⟨ρ,hρ,K,hK,f,hf⟩ := white_measurable_family b h
  refine ⟨ρ,hρ,K,hK,f,hf,white_family_restart (b:=b) h hf,?_⟩
  intro Ω m P hp F hc hr μ X u W x
  obtain ⟨hm,he⟩ := white_original (b:=b) x hf
  exact ⟨hm,he,white_reader_adapted (b:=b) x hf,white_restart_all (b:=b) x hf,
    fun _ _ y => white_unique (b:=b) x y,
    fun _ _ _ y => white_order (b:=b) x y⟩

theorem strong_regularization_marked (δ : Stable.Index) (b : Fixed δ.val) (h : RootAux.Admissible δ.val γ) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Laws MarkedData) (_ : IsMarkovKernel K) (f : Reader MarkedData),
      RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f ∧
      MarkedRestart.{w} δ ρ f ∧
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {μ : State} {X : Paths.Process Ω} {u : Paths.Field Ω} {D : Stable.MarkedPRM δ P F},
        MarkedPath D b.scheme γ μ X u →
          MeasurePreserving (fullArray D .all) P ρ ∧
          (∀ᵐ z ∂P, ∀ t, (f (μ,fullArray D .all z)).val t = X t z) ∧
          (∀ t, Measurable[jumpPast D t] (fun z => (f (μ,fullArray D .all z)).val t)) ∧
          (∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t, X (r+t) z = (f (X r z,futureArray D r z)).val t) ∧
          (∀ (Y : Paths.Process Ω) (v : Paths.Field Ω), MarkedPath D b.scheme γ μ Y v →
            ∀ᵐ z ∂P, ∀ t, X t z = Y t z) ∧
          (∀ (ν : State) (Y : Paths.Process Ω) (v : Paths.Field Ω),
            MarkedPath D b.scheme γ ν Y v → μ.toMeasure ≤ ν.toMeasure →
            ∀ᵐ z ∂P, ∀ t, (X t z).toMeasure ≤ (Y t z).toMeasure) := by
  obtain ⟨ρ,hρ,K,hK,f,hf⟩ := marked_measurable_family δ b h
  refine ⟨ρ,hρ,K,hK,f,hf,marked_family_restart (b:=b) h hf,?_⟩
  intro Ω m P hp F hc hr μ X u D x
  obtain ⟨hm,he⟩ := marked_original_map (b:=b) x hf
  exact ⟨hm,he,marked_reader_adapted (b:=b) x hf,marked_restart_all (b:=b) x hf,
    fun _ _ y => marked_unique (b:=b) x y,
    fun _ _ _ y => marked_order (b:=b) x y⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.strong_regularization_white
#print axioms Unified.Local16.Strong.strong_regularization_white
#check @Unified.Local16.Strong.strong_regularization_marked
#print axioms Unified.Local16.Strong.strong_regularization_marked
