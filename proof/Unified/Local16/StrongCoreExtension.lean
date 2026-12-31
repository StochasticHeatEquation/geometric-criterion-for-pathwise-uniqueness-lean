import Unified.CoupleProductBase

/- The completed marked source of the marked series retains a standard
Borel core. This also handles a completed first coordinate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace Unified.Local16.Strong
open Couple (Core)

theorem core_extension {A B : Type*} [m : MeasurableSpace A] [n : MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B] (P : Measure A)
    (Q : Measure (NullMeasurableSpace A P × B))
    (hq : MeasurePreserving (fun z => z.1) Q.completion P.completion) :
    Core Q.completion := by
  let X := NullMeasurableSpace A P
  let Y := NullMeasurableSpace (X × B) Q
  let σ := (inferInstance : MeasurableSpace (A × B))
  have hm : @Measurable X A inferInstance m (fun x => x) :=
    (measurable_id.nullMeasurable (μ:=P)).measurable'
  have hu : @Measurable (X × B) (A × B) inferInstance σ (fun z => (z.1,z.2)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  have le : σ ≤ (inferInstance : MeasurableSpace Y) :=
    fun _ hs => (hu hs).nullMeasurableSet
  let R : Measure (A × B) := Q.completion.trim le
  have hf : MeasurePreserving Prod.fst R P := by
    refine ⟨measurable_fst,?_⟩
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    exact (trim_measurableSet_eq (μ:=Q.completion) le (measurable_fst hs)).trans
      (hq.measure_preimage (hm hs).nullMeasurableSet)
  have un (s : Set A) (hs : @MeasurableSet X inferInstance s) : NullMeasurableSet s P := hs
  have hr : @NullMeasurable (A × B) X σ inferInstance (fun z => z.1) R := by
    intro s hs
    exact (un s hs).preimage hf.quasiMeasurePreserving
  have hb : @Measurable (NullMeasurableSpace (A × B) R) (X × B) inferInstance inferInstance
      (fun z => (z.1,z.2)) := hr.measurable'.prodMk (measurable_snd.nullMeasurable (μ:=R)).measurable'
  have hsub (S : Set (X × B)) (hS : MeasurableSet S) : @NullMeasurableSet (A × B) σ S R := hb hS
  have back : MeasurePreserving (fun z => (z.1,z.2)) R.completion Q := by
    refine ⟨hb,?_⟩
    ext S hS
    rw [Measure.map_apply hb hS]
    exact trim_nullMeasurableSet_eq (μ:=Q.completion) le (hsub S hS)
  have agree (S : Set (X × B)) (hS : NullMeasurableSet S Q) :
      @NullMeasurableSet (A × B) σ S R :=
    (hS.preimage back.quasiMeasurePreserving).measurable_of_complete
  exact ⟨σ,le,inferInstanceAs (StandardBorelSpace (A × B)),fun S hS => agree S hS⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.core_extension
#print axioms Unified.Local16.Strong.core_extension
