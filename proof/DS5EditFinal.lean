import DS5Accepted

/-! One B106 reader, chosen jointly in the initial measure. On the counting
    law and on every fresh fibre it solves the original edited equation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open Unified.Local16 Strong
open SHEClosed.Actual.Tight.Series (MarkedPath)
open G23.JointLaw (MarkedData MarkedLaw)
open SHEUnified.Group22.PathReader (leftDensity)
open DS5.Config DS5.Accepted
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Final
set_option maxHeartbeats 850000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {a : Index} {A : Set ℝ} {ξ γ : ℝ}

def mapPath (f : Reader MarkedData) : MapPath := fun g z t => (f (g,z)).val t
def field (a : Index) (f : Reader MarkedData) (x : FiniteMeasure ℝ) : Paths.Field (Sample a) :=
  leftDensity (track (onInput f x (record a)))

def conclusion (a : Index) (f : Reader MarkedData) (A : Set ℝ) (ξ γ : ℝ) : Prop :=
  ∀ x : FiniteMeasure ℝ, ∀ (W : Window a) (T : Input → Input)
      (C : Set Input) (w : Input → ℝ),
    Measurable T → (∀ t, Measurable[rawCounts t,rawCounts t] T) →
    Edit W T C w → Dominated a T →
    EditedEquation W T C w A ξ γ x (mapPath f) (field a f x)

def conditional (a : Index) (f : Reader MarkedData) (A : Set ℝ) (ξ γ : ℝ) : Prop :=
  ∀ {Ξ : Type*} [m : MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (g : Ξ → FiniteMeasure ℝ) (W : Ξ → Window a) (T : Ξ → Input → Input)
    (C : Ξ → Set Input) (w : Ξ → Input → ℝ),
    (∀ᵐ x ∂Q, Measurable (T x) ∧ (∀ t, Measurable[rawCounts t,rawCounts t] (T x)) ∧
      Edit (W x) (T x) (C x) (w x) ∧ Dominated a (T x)) →
    IndepFun (Prod.fst : Ξ × Sample a → Ξ) (fun p => N a p.2) (Q.prod (probLaw a)) ∧
    (Q.prod (probLaw a)).map (fun p => N a p.2) = law a ∧
    ∀ᵐ x ∂Q, EditedEquation (W x) (T x) (C x) (w x) A ξ γ (g x) (mapPath f) (field a f (g x))

theorem conditional_of_conclusion {f : Reader MarkedData} (h : conclusion a f A ξ γ) :
    conditional a f A ξ γ := by
  intro Ξ m Q hp g W T C w he
  exact ⟨(fresh Q a).1,(fresh Q a).2,
    he.mono fun x hx => h _ _ _ _ _ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2⟩

theorem edited_mark_source (a : Index) (hγ : 1/a.val ≤ γ) (hγ' : γ < 1)
    (hξ : 0 < ξ) (ha : OrdConnected A) (hb : Bornology.IsBounded A) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Laws MarkedData) (_ : IsMarkovKernel K) (f : Reader MarkedData),
      RepresentsFamily (MarkedLaw.{0} (α:=a) (marked_reg a ξ hξ A ha hb) γ) ρ K f ∧
      MarkedRestart.{0} a ρ f ∧ MeasurePreserving (record a) (probLaw a) ρ ∧
      (∀ x, MarkedPath (driver a) (Results.active a ξ hξ A ha hb) γ x
        (fun t ω => mapPath f x (record a ω) t) (field a f x)) ∧
      conclusion a f A ξ γ ∧ conditional a f A ξ γ := by
  have hg : RootAux.Admissible a.val γ := ⟨a.property.1,a.property.2.le,hγ,hγ'⟩
  obtain ⟨ρ,hρ,K,hK,f,hf,hr,hi⟩ :=
    marked_regular_input.{0} a (marked_reg a ξ hξ A ha hb) hg
  obtain ⟨hrec,path⟩ := hi (driver a)
  have k : conclusion a f A ξ γ := by
    intro x W T C w hT ht he hd
    exact Config.edited_mark_source _ _ _ hξ ha hb (path x).1 hT ht he (dominated_ac hd)
  exact ⟨ρ,hρ,K,hK,f,hf,hr,hrec,fun x => (path x).1,k,conditional_of_conclusion k⟩

#print axioms conditional_of_conclusion
#print axioms edited_mark_source
end DS5.Final
