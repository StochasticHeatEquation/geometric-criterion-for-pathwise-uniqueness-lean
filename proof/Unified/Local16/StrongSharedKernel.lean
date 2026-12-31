import Unified.Local16.StrongRegularInput

/- Match the path-first probability kernel, the input-first kernel,
the common reader and the actual equation in any ambient universe.
All kernels and all readers are outputs of the same statement. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance SharedKernel_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open SheTheorem
open G23.JointLaw (Regular Joint IsKernel WhiteLaw MarkedLaw law WhiteData MarkedData whiteRecord)
open Group17.StableArray (fullArray futureArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe w
variable {γ : ℝ}

theorem white_shared_kernel (b : Regular 2) (h : RootAux.Admissible 2 γ) :
    ∃ Q : State → ProbabilityMeasure (Joint WhiteData),
      IsKernel Q ∧ (∀ μ, WhiteLaw.{0} b γ μ (Q μ)) ∧
      ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
        (K : Laws WhiteData) (_ : IsMarkovKernel K) (f : Reader WhiteData),
        RepresentsFamily (WhiteLaw.{0} b γ) ρ K f ∧ WhiteRestart.{w} ρ f ∧
        (∀ μ, (Q μ : Measure (Joint WhiteData)).map Prod.swap = K μ) ∧
        (∀ μ, (K μ).fst = ρ ∧
          ∀ᵐ a ∂ρ, (K μ).condKernel a = Measure.dirac (f (μ,a)) ∧
            K.condKernel (μ,a) = Measure.dirac (f (μ,a))) ∧
        ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)
          {μ : State} {X : Paths.Process Ω} {u : Paths.Field Ω},
          WhitePath W b.val γ μ X u →
          law P μ X (whiteRecord W) = Q μ ∧
          MeasurePreserving (whiteRecord W) P ρ ∧
          (∀ᵐ z ∂P, ∀ t, (f (μ,whiteRecord W z)).val t = X t z) ∧
          ∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t,
            X (r+t) z = (f (X r z,futureWhite W r z)).val t := by
  obtain ⟨c,rfl⟩ := regular_as_fixed b
  obtain ⟨Q,hq,hu,_,hk⟩ := white_graph_family c h
  obtain ⟨ρ,hρ,K,hK,f,hf,hs,_⟩ := white_on_every_input.{w} c h
  refine ⟨Q,hk,hq,ρ,hρ,K,hK,f,hf,hs,fun μ => hf.unique μ _ ⟨Q μ,hq μ,rfl⟩,
    reader_dirac hf,?_⟩
  intro Ω m P hP F hF hR W μ X u x
  obtain ⟨S,hc,V,Y,v,y⟩ := white_source c h μ
  have hq' : WhiteLaw.{0} c.regular γ μ (law S.P μ Y (whiteRecord V)) :=
    ⟨h,S,V,Y,v,⟨y.data,y.equation⟩,rfl⟩
  have hx := white_original (b:=c) x hf
  exact ⟨(white_joint (b:=c) hc x y).trans (hu μ _ hq'),hx.1,hx.2,
    white_restart_all (b:=c) x hf⟩

theorem marked_shared_kernel (δ : Stable.Index) (b : Regular δ.val)
    (h : RootAux.Admissible δ.val γ) :
    ∃ Q : State → ProbabilityMeasure (Joint MarkedData),
      IsKernel Q ∧ (∀ μ, MarkedLaw.{0} (α:=δ) b γ μ (Q μ)) ∧
      ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
        (K : Laws MarkedData) (_ : IsMarkovKernel K) (f : Reader MarkedData),
        RepresentsFamily (MarkedLaw.{0} (α:=δ) b γ) ρ K f ∧ MarkedRestart.{w} δ ρ f ∧
        (∀ μ, (Q μ : Measure (Joint MarkedData)).map Prod.swap = K μ) ∧
        (∀ μ, (K μ).fst = ρ ∧
          ∀ᵐ a ∂ρ, (K μ).condKernel a = Measure.dirac (f (μ,a)) ∧
            K.condKernel (μ,a) = Measure.dirac (f (μ,a))) ∧
        ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
          (D : Stable.MarkedPRM δ P F) {μ : State} {X : Paths.Process Ω} {u : Paths.Field Ω},
          MarkedPath D b.val γ μ X u →
          law P μ X (fullArray D .all) = Q μ ∧
          MeasurePreserving (fullArray D .all) P ρ ∧
          (∀ᵐ z ∂P, ∀ t, (f (μ,fullArray D .all z)).val t = X t z) ∧
          ∀ r : ℝ≥0, ∀ᵐ z ∂P, ∀ t,
            X (r+t) z = (f (X r z,futureArray D r z)).val t := by
  obtain ⟨c,rfl⟩ := regular_as_fixed b
  obtain ⟨Q,hq,hu,_,hk⟩ := marked_graph_family δ c h
  obtain ⟨ρ,hρ,K,hK,f,hf,hs,_⟩ := marked_on_every_input.{w} δ c h
  refine ⟨Q,hk,hq,ρ,hρ,K,hK,f,hf,hs,fun μ => hf.unique μ _ ⟨Q μ,hq μ,rfl⟩,
    reader_dirac hf,?_⟩
  intro Ω m P hP F hF hR D μ X u x
  obtain ⟨S,hc,J,Y,v,y⟩ := marked_source δ c h μ
  have hq' : MarkedLaw.{0} (α:=δ) c.regular γ μ (law S.P μ Y (fullArray J .all)) :=
    ⟨h,S,J,Y,v,⟨y.data,y.equation⟩,rfl⟩
  have hx := marked_original_map (b:=c) x hf
  exact ⟨(marked_joint (b:=c) hc x y).trans (hu μ _ hq'),hx.1,hx.2,
    marked_restart_all (b:=c) x hf⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.white_shared_kernel
#print axioms Unified.Local16.Strong.white_shared_kernel
#check @Unified.Local16.Strong.marked_shared_kernel
#print axioms Unified.Local16.Strong.marked_shared_kernel
