import L14Increment.Lift
import L14Increment.FromSymbols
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

open Marked WhiteSteps
namespace Rows
variable {hs : 1/orderedAlpha (some a) ≤ γ ∧ γ < 1}
  {hw : 1/orderedAlpha none ≤ γ ∧ γ < 1}

def Realized (R : Rows i hg ν δ) : Prop :=
  ∃ (Γ : Type) (_ : MeasurableSpace Γ) (Q : Measure Γ) (_ : IsProbabilityMeasure Q)
    (_ : Q.IsComplete) (Z : Γ → Full) (hz : Measurable Z) (φ : ℕ → ℕ),
    StrictMono φ ∧
    TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law i) Q ∧
    Nonempty (RecoveredPair i γ ν δ Q (usual Q (history (source i) hz)) (Prod.fst ∘ Z))

theorem stable_realized (R : Rows (some a) hs ν δ) (h : ReadLaw a) : R.Realized := by
  obtain ⟨Γ,mΓ,Q,pQ,cQ,Z,hz,g₁,g₂,φ,hφ,lim,h₁,h₂,e₁,e₂⟩ := R.rich_source h
  refine ⟨Γ,mΓ,Q,pQ,cQ,Z,hz,φ,hφ,lim,R.rich_recover hz hφ lim ?_ ?_⟩
  · exact original_driver (a:=a) (C:=Prod.fst ∘ Prod.snd ∘ Z) hz h₁
      (fun t => (observation a Z t).snd.fst) (fun t => (R.rich_fresh hz lim t).1) e₁
  · exact original_driver (a:=a) (C:=Prod.snd ∘ Prod.snd ∘ Z) hz h₂
      (fun t => (observation a Z t).snd.snd) (fun t => (R.rich_fresh hz lim t).2) e₂

theorem white_realized (R : Rows none hw ν δ)
    (hc : Compound auxiliaryIndex) (hq : Quadratic auxiliaryIndex) : R.Realized := by
  obtain ⟨L,φ,hφ,hl⟩ := R.rich_subseq
  let Γ := NullMeasurableSpace Full (L : Measure Full)
  let Q : Measure Γ := (L : Measure Full).completion
  let Z : Γ → Full := fun z => z
  have pQ : IsProbabilityMeasure Q := ⟨measure_univ (μ:=(L : Measure Full))⟩
  have cQ : Q.IsComplete := by unfold Q; infer_instance
  have hz : Measurable Z := (measurable_id.nullMeasurable (μ:=(L : Measure Full))).measurable'
  have lim : TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law none) Q := by
    refine ⟨hl.forall_aemeasurable,hz.aemeasurable,?_⟩
    have em : Q.map Z = L := by
      ext A hA
      rw [Measure.map_apply hz hA]
      rfl
    have e : (Q.map Z).toProbabilityMeasure = ((L : Measure Full).map id).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective (em.trans Measure.map_id.symm)
    rw [e]
    exact hl.tendsto
  obtain ⟨up,lo⟩ := R.rich_both hz lim
  refine ⟨Γ,inferInstance,Q,pQ,cQ,Z,hz,φ,hφ,lim,R.rich_recover hz hφ lim ?_ ?_⟩
  · exact white_driver (hw:=hw) hz.fst.fst (ν+δ) R.upperDriver
      (lim.continuous_comp continuous_fst.fst) up
      (grid (P':=law none) (F':=past none) (fun n => R.upperDriver (φ n)) hc hq hφ
        (lim.continuous_comp continuous_fst.fst.snd))
  · exact white_driver (hw:=hw) hz.fst.snd ν (fun _ => madeDriver (source none))
      (lim.continuous_comp continuous_fst.snd) lo
      (grid (P':=law none) (F':=past none) (fun _ => madeDriver (source none)) hc hq hφ
        (lim.continuous_comp continuous_fst.snd.snd))

end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Rows.Realized
#print axioms SHEUnified.L14Increment.Rows.stable_realized
#print axioms SHEUnified.L14Increment.Rows.white_realized
