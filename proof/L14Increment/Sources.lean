import L14Increment.Attach
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200
open Marked
namespace Marked

theorem attach_pair {E : Type} [MeasurableSpace E] [StandardBorelSpace E] {C₁ C₂ : Ω → E}
    {X : Source a → E} (hc₁ : Measurable C₁) (hc₂ : Measurable C₂) (hx : Measurable X)
    (law₁ : P.map C₁ = (sourceLaw a).map X) (law₂ : P.map C₂ = (sourceLaw a).map X) :
    ∃ (Γ : Type) (_ : MeasurableSpace Γ) (R : Measure Γ) (_ : IsProbabilityMeasure R)
      (_ : R.IsComplete) (q : Γ → Ω) (g₁ g₂ : Γ → Source a),
      MeasurePreserving q R P ∧ MeasurePreserving g₁ R (sourceLaw a) ∧
      MeasurePreserving g₂ R (sourceLaw a) ∧
      (∀ᵐ z ∂R, C₁ (q z) = X (g₁ z)) ∧ (∀ᵐ z ∂R, C₂ (q z) = X (g₂ z)) := by
  obtain ⟨Γ₁,m₁,R₁,p₁,c₁,q₁,g₁,hq₁,hg₁,e₁⟩ := attach hc₁ hx law₁
  have l₂ : R₁.map (C₂ ∘ q₁) = (sourceLaw a).map X := by
    rw [← Measure.map_map hc₂ hq₁.measurable,hq₁.map_eq,law₂]
  obtain ⟨Γ₂,m₂,R₂,p₂,c₂,q₂,g₂,hq₂,hg₂,e₂⟩ := attach (hc₂.comp hq₁.measurable) hx l₂
  exact ⟨Γ₂,m₂,R₂,p₂,c₂,q₁ ∘ q₂,g₁ ∘ q₂,g₂,hq₁.comp hq₂,hg₁.comp hq₂,hg₂,
    hq₂.quasiMeasurePreserving.ae e₁,e₂⟩

end Marked
namespace Rows
variable {hs : 1/orderedAlpha (some a) ≤ γ ∧ γ < 1}

theorem rich_source (R : Rows (some a) hs ν δ) (h : ReadLaw a) :
    ∃ (Γ : Type) (_ : MeasurableSpace Γ) (Q : Measure Γ) (_ : IsProbabilityMeasure Q)
      (_ : Q.IsComplete) (Z : Γ → Full) (_ : Measurable Z)
      (g₁ g₂ : Γ → Source a) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law (some a)) Q ∧
      MeasurePreserving g₁ Q (sourceLaw a) ∧ MeasurePreserving g₂ Q (sourceLaw a) ∧
      (∀ᵐ z ∂Q, ((Z z).2.1,(Z z).1.1.2) =
        (counts (madeDriver a) (g₁ z),Limit.stable (madeDriver a) (g₁ z))) ∧
      (∀ᵐ z ∂Q, ((Z z).2.2,(Z z).1.2.2) =
        (counts (madeDriver a) (g₂ z),Limit.stable (madeDriver a) (g₂ z))) := by
  obtain ⟨L,φ,hφ,hl⟩ := R.rich_subseq
  obtain ⟨l₁,l₂⟩ := R.rich_link h hφ hl
  let D := madeDriver a
  let X := fun y => (counts D y,Limit.stable D y)
  let C₁ := fun y : Full => (y.2.1,y.1.1.2)
  let C₂ := fun y : Full => (y.2.2,y.1.2.2)
  have mx : Measurable X := (counts_meas D).prodMk (stable_meas D)
  have m₁ : Measurable C₁ := measurable_snd.fst.prodMk measurable_fst.fst.snd
  have m₂ : Measurable C₂ := measurable_snd.snd.prodMk measurable_fst.snd.snd
  obtain ⟨Γ,mΓ,Q,pQ,cQ,Z,g₁,g₂,hZ,h₁,h₂,e₁,e₂⟩ :=
    attach_pair (P:=(L : Measure Full)) m₁ m₂ mx l₁ l₂
  refine ⟨Γ,mΓ,Q,pQ,cQ,Z,hZ.measurable,g₁,g₂,φ,hφ,?_,h₁,h₂,e₁,e₂⟩
  refine ⟨hl.forall_aemeasurable,hZ.measurable.aemeasurable,?_⟩
  have e : (Q.map Z).toProbabilityMeasure = ((L : Measure Full).map id).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (hZ.map_eq.trans Measure.map_id.symm)
  rw [e]
  exact hl.tendsto

end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.attach_pair
#print axioms SHEUnified.L14Increment.Rows.rich_source
