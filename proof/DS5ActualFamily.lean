import DS5EditFinal

/-! Every representative of the accepted kernel works, with the same
    counting configuration and no requirement of a common exceptional set. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable SheTheorem
open Unified.Local16 Strong
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open SHEUnified.Group22.PathReader (leftDensity)
open Group17.StableArray (fullArray)
open DS5.Accepted
open scoped NNReal ENNReal
namespace DS5.Final
set_option maxHeartbeats 1100000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {a : Index} {A : Set ℝ} {ξ γ : ℝ}

theorem marked_path (D : MarkedPRM a P F) (x : FiniteMeasure ℝ)
    (b : Regular a.val) (hg : RootAux.Admissible a.val γ)
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=a) b γ) ρ K f) :
    let X := track (onInput f x (fullArray D .all))
    MarkedPath D b.val γ x X (leftDensity X) := by
  obtain ⟨c,rfl⟩ := regular_as_fixed b
  exact realize_marked D x (b:=c) hg hf

theorem white_path (W : WhiteNoise P F) (x : FiniteMeasure ℝ)
    (b : Regular 2) (hg : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b γ) ρ K f) :
    let X := track (onInput f x (whiteRecord W))
    WhitePath W b.val γ x X (leftDensity X) := by
  obtain ⟨c,rfl⟩ := regular_as_fixed b
  exact realize_white W x (b:=c) hg hf

theorem edited_for_reader (hγ : 1/a.val ≤ γ) (hγ' : γ < 1)
    (hξ : 0 < ξ) (ha : OrdConnected A) (hb : Bornology.IsBounded A)
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=a) (marked_reg a ξ hξ A ha hb) γ) ρ K f) :
    (∀ x, MarkedPath (Config.driver a) (Results.active a ξ hξ A ha hb) γ x
      (fun t ω => mapPath f x (Config.record a ω) t) (field a f x)) ∧
    conclusion a f A ξ γ ∧ conditional a f A ξ γ := by
  have hg : RootAux.Admissible a.val γ := ⟨a.property.1,a.property.2.le,hγ,hγ'⟩
  have hx (x : FiniteMeasure ℝ) := marked_path (Config.driver a) x _ hg hf
  have he : conclusion a f A ξ γ := by
    intro x W T C w hT ht e hd
    exact Config.edited_mark_source _ _ _ hξ ha hb (hx x) hT ht e (Config.dominated_ac hd)
  exact ⟨hx,he,conditional_of_conclusion he⟩

#print axioms marked_path
#print axioms white_path
#print axioms edited_for_reader
end DS5.Final
