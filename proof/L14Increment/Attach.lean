import L14Increment.AttachSource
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

theorem source_lift [P.IsComplete] {f : Ω → Cloud} (hf : MeasurePreserving f P (cloudLaw a)) :
    MeasurePreserving (show Ω → Source a from f) P (sourceLaw a) := by
  have hm : Measurable (show Ω → Source a from f) := by
    intro S hS
    have e : NullMeasurableSet (show Set Cloud from S) (cloudLaw a) := hS
    exact (e.preimage hf.quasiMeasurePreserving).measurable_of_complete
  refine ⟨hm,?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  exact hf.measure_preimage hS

theorem attach {E : Type} [MeasurableSpace E] [StandardBorelSpace E] {C : Ω → E}
    {X : Source a → E} (hc : Measurable C) (hx : Measurable X)
    (law : P.map C = (sourceLaw a).map X) :
    ∃ (Γ : Type) (_ : MeasurableSpace Γ) (R : Measure Γ) (_ : IsProbabilityMeasure R)
      (_ : R.IsComplete) (q : Γ → Ω) (g : Γ → Source a),
      MeasurePreserving q R P ∧ MeasurePreserving g R (sourceLaw a) ∧
      ∀ᵐ z ∂R, C (q z) = X (g z) := by
  obtain ⟨R,hR,hq,hg,eq⟩ := add_source hc hx law
  let Γ := NullMeasurableSpace (Ω × Cloud) R
  let π : Γ → Ω × Cloud := fun z => z
  have mp : MeasurePreserving π R.completion R := by
    refine ⟨(measurable_id.nullMeasurable (μ:=R)).measurable',?_⟩
    ext S hS
    rw [Measure.map_apply (show Measurable π from
        (measurable_id.nullMeasurable (μ:=R)).measurable') hS]
    rfl
  let q : Γ → Ω := Prod.fst ∘ π
  let g : Γ → Source a := Prod.snd ∘ π
  have inst : IsProbabilityMeasure R.completion := ⟨measure_univ (μ:=R)⟩
  have mg : MeasurePreserving g R.completion (sourceLaw a) := source_lift (hg.comp mp)
  have mX : NullMeasurable (show Cloud → E from X) (cloudLaw a) := fun _ h => hx h
  let e := mX.aemeasurable
  let Y := e.mk (show Cloud → E from X)
  have hY : Measurable Y := e.measurable_mk
  have hh : ∀ᵐ u ∂sourceLaw a, X u = Y (points a u) := e.ae_eq_mk
  have ms : MeasurableSet {u : E × Cloud | u.1 = Y u.2} :=
    measurableSet_eq_fun measurable_fst (hY.comp measurable_snd)
  have obs : ∀ᵐ z ∂R, C z.1 = Y z.2 := by
    have hh' : Measurable (fun z : Ω × Cloud => (C z.1,z.2)) :=
      (hc.comp measurable_fst).prodMk measurable_snd
    apply (ae_map_iff hh'.aemeasurable ms).mp
    rw [eq]
    exact (ae_map_iff (hx.prodMk (points_meas a)).aemeasurable ms).mpr hh
  refine ⟨Γ,inferInstance,R.completion,inst,inferInstance,q,g,hq.comp mp,mg,?_⟩
  filter_upwards [mp.quasiMeasurePreserving.ae obs,mg.quasiMeasurePreserving.ae hh] with z h k
  exact h.trans k.symm

end Marked

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.source_lift
#print axioms SHEUnified.L14Increment.Marked.attach
