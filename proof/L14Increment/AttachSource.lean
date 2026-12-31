import L14Increment.RichLink
import L14Increment.RichFuture
import L14Increment.RichBoth
import Mathlib.Probability.Kernel.CondDistrib
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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

set_option synthInstance.maxSize 1100
open Marked
namespace Marked

open scoped ProbabilityTheory
open ProbabilityTheory.Kernel

theorem attach_joint {E : Type*} [MeasurableSpace E] {C : Ω → E}
    {X : Source a → E} (hc : Measurable C) (hx : Measurable X)
    (law : P.map C = (sourceLaw a).map X) :
    ∃ R : Measure (Ω × Cloud), IsProbabilityMeasure R ∧
      R.map Prod.fst = P ∧
      R.map (fun z => (C z.1,z.2)) = (sourceLaw a).map (fun ω => (X ω,points a ω)) := by
  let B := condDistrib (points a) X (sourceLaw a)
  let R := P ⊗ₘ B.comap C hc
  refine ⟨R,inferInstance,Measure.fst_compProd _ _,?_⟩
  rw [← compProd_map_condDistrib hx.aemeasurable (points_meas a).aemeasurable,← law]
  ext s hs
  have hp : Measurable (fun z : Ω × Cloud => (C z.1,z.2)) :=
    (hc.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hp hs,Measure.compProd_apply (hp hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ:=B) hs) hc]
  rfl

theorem add_source {E : Type*} [MeasurableSpace E] {C : Ω → E}
    {X : Source a → E} (hc : Measurable C) (hx : Measurable X)
    (law : P.map C = (sourceLaw a).map X) :
    ∃ R : Measure (Ω × Cloud), IsProbabilityMeasure R ∧
      MeasurePreserving Prod.fst R P ∧ MeasurePreserving Prod.snd R (cloudLaw a) ∧
      R.map (fun z => (C z.1,z.2)) = (sourceLaw a).map (fun ω => (X ω,points a ω)) := by
  obtain ⟨R,hR,hp,he⟩ := attach_joint hc hx law
  refine ⟨R,hR,⟨measurable_fst,hp⟩,⟨measurable_snd,?_⟩,he⟩
  have e := congrArg (Measure.map Prod.snd) he
  have mp : Measurable (fun z : Ω × Cloud => (C z.1,z.2)) := (hc.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map measurable_snd mp,
    Measure.map_map measurable_snd (hx.prodMk (points_meas a))] at e
  exact e.trans (points_preserving a).map_eq

end Marked

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.attach_joint
#print axioms SHEUnified.L14Increment.Marked.add_source
