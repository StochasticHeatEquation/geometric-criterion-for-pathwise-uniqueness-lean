import STV8Final

/-! A reader exists for every permitted regularization. The bounds hold
for every representative of its joint law and on any usual space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

variable {γ ρ c C q H : ℝ}

/-- Gaussian V8 success transfer conditional on the previous proposition. -/
theorem white (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hρ : ReturnExponent.{z} 2 γ ρ) (hstrict : scaling 2 γ + ρ < 1)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling 2 γ + 1/2 < H)
    (growth : OrderedGrowth.{0,z} 2 γ ρ) :
    (∀ ξ : ℝ, 0 < ξ → ∃ (L : Measure WhiteData) (_ : IsProbabilityMeasure L)
      (f : Reader WhiteData), whiteMaps γ ξ univ L f ∧ WhiteRestart.{v} L f) ∧
    ConditionalBounds.{v,w} (whiteMaps γ) 2 γ c C H q := by
  refine ⟨?_,success_white hg hg' hρ hstrict hc hC hq hH growth⟩
  intro ξ hp
  have ha : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  obtain ⟨_,_,_,L,hl,K,hK,f,hf,hr,_⟩ := white_shared_kernel.{v} (whiteScheme ξ hp) ha
  exact ⟨L,hl,f,⟨rfl,hp,K,hK,hf⟩,hr⟩

/-- Stable V8 success transfer conditional on the previous proposition. -/
theorem marked (a : Stable.Index) (hg : 1/a.val ≤ γ) (hg' : γ < 1)
    (hρ : ReturnExponent.{z} a.val γ ρ) (hstrict : scaling a.val γ + ρ < 1)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling a.val γ + 1/2 < H)
    (growth : OrderedGrowth.{0,z} a.val γ ρ) :
    (∀ (ξ : ℝ) (U : Set ℝ), 0 < ξ → OrdConnected U → Bornology.IsBounded U →
      ∃ (L : Measure MarkedData) (_ : IsProbabilityMeasure L)
        (f : Reader MarkedData), markMaps a γ ξ U L f ∧ MarkedRestart.{v} a L f) ∧
    ConditionalBounds.{v,w} (markMaps a γ) a.val γ c C H q := by
  refine ⟨?_,success_marked a hg hg' hρ hstrict hc hC hq hH growth⟩
  intro ξ U hp hu hb
  have ha : RootAux.Admissible a.val γ := ⟨a.property.1,a.property.2.le,hg,hg'⟩
  obtain ⟨_,_,_,L,hl,K,hK,f,hf,hr,_⟩ :=
    marked_shared_kernel.{v} a (markScheme a ξ hp U hu hb) ha
  exact ⟨L,hl,f,⟨hp,hu,hb,K,hK,hf⟩,hr⟩

end DS5.Success.V8

#check @DS5.Success.V8.white
#print axioms DS5.Success.V8.white
#check @DS5.Success.V8.marked
#print axioms DS5.Success.V8.marked
