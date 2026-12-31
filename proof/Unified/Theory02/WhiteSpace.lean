import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

noncomputable section
namespace Unified.Theory02.WhiteTerminal
universe v

/-- Copy a usual filtered space with a prescribed independent future to Type v. -/
theorem lift_space {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {J : ℝ≥0 → MeasurableSpace Ω} (h : ∀ s, Indep (F s) (J s) P) :
    ∃ (S : Type v) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (e : S → Ω), MeasurePreserving e Q P ∧
      (∀ s, @Measurable S Ω (G s) (F s) e) ∧ ∀ s, Indep (G s) ((J s).comap e) Q := by
  let S := ULift.{v} Ω
  let e : S ≃ᵐ Ω := MeasurableEquiv.ulift
  let Q := P.map e.symm
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  let G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S) :=
    { seq := fun s => (F s).map e.symm
      mono' := fun _ _ hs => MeasurableSpace.map_mono (F.mono hs)
      le' := fun s => MeasurableSpace.map_mono (F.le s) }
  have hr : G.IsRightContinuous := by
    constructor
    intro s
    have hs := MeasurableSpace.map_mono (f:=e.symm) (Filtration.IsRightContinuous.RC (𝓕:=F) s)
    rw [Filtration.rightCont_eq] at hs ⊢
    simp only [MeasurableSpace.map_iInf] at hs
    exact hs
  have hc : G.IsComplete Q := by
    constructor
    intro A ha s
    change P.map e.symm A = 0 at ha
    rw [e.symm.map_apply] at ha
    exact Filtration.IsComplete.measurableSet_of_null (𝓕:=F) ha s
  have hp : MeasurePreserving e Q P := by
    refine ⟨e.measurable,?_⟩
    unfold Q
    rw [Measure.map_map e.measurable e.symm.measurable,e.self_comp_symm,Measure.map_id]
  have ha : ∀ s, @Measurable S Ω (G s) (F s) e := fun _ _ hs => hs
  have hi : ∀ s, Indep (G s) (MeasurableSpace.comap e (J s)) Q := by
    intro s
    rw [Indep_iff]
    rintro A _ hA ⟨B,hB,rfl⟩
    unfold Q
    rw [e.symm.map_apply,e.symm.map_apply,e.symm.map_apply]
    exact (Indep_iff _ _ _).mp (h s) (e.symm ⁻¹' A) B hA hB
  exact ⟨S,inferInstance,Q,hQ,G,hr,hc,e,hp,ha,hi⟩

#print axioms lift_space
end Unified.Theory02.WhiteTerminal
