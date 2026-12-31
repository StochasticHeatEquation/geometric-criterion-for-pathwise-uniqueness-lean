import BlockIndep

/- Restrict the actual, relabelled finite history on the original marked
PRM. Each count identity is used on its own a.e. set. -/
open MeasureTheory Set Filter Unified Unified.Stable ProbabilityTheory
  SHEClosed.Actual SHEClosed.Actual.Driven
open scoped NNReal ENNReal
namespace CriticalGeometry

noncomputable def block (E : Set ℝ) (M : Tape) : Tape :=
  ⟨(M : Measure Point).restrict {z | z.2.1 ∈ E},inferInstance⟩

theorem blockMeas {E : Set ℝ} (me : MeasurableSet E) : Measurable (block E) := by
  have m : MeasurableSet {z : Point | z.2.1 ∈ E} := measurable_snd.fst me
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro U mu
  simp only [Measure.restrict_apply mu]
  exact (Measure.measurable_coe (mu.inter m)).comp measurable_subtypeVal

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {n : ℕ}
    (D : MarkedPRM a P F) (L : Limit.Layer a n) (t : ℝ≥0)

noncomputable def recordTape (w : Ω) := history n (observed D L w) t

theorem recordMeas [F.IsComplete P] : Measurable (recordTape D L t) := by
  have a : Measurable (fun z : ℝ≥0 × Ω => history n (observed D L z.2) z.1) :=
    (history_pred D L).mono (SheTheorem.predictable_le_ambient F) le_rfl
  have h := a.comp (measurable_prodMk_left (x:=t) (β:=Ω))
  exact h

theorem blockRead {E : Set ℝ} (me : MeasurableSet E)
    (i : {U : Set Point // MeasurableSet U}) :
    ∃ A : Window a, (∀ z ∈ A.carrier, (Limit.relabel L z).2.1 ∈ E) ∧
      tapeEval (block E ∘ recordTape D L t) i =ᵐ[P] fun w => (D.count A w : ℝ≥0∞) := by
  let B : Set Point := {z | z.2.1 ∈ E}
  let U := i.val ∩ B ∩ sector n t
  have mb : MeasurableSet B := measurable_snd.fst me
  have mu : MeasurableSet U := (i.property.inter mb).inter (sector_meas n t)
  have sub : U ⊆ region n t := fun z hz => ⟨⟨hz.2.1,hz.2.2.1.le⟩,hz.2.2.2⟩
  have fin := ne_top_of_le_ne_top ((Limit.boxes D L).2.2.1 t) (measure_mono sub)
  refine ⟨Limit.pullWindow L U mu fin,fun _ hz => hz.1.1.2,?_⟩
  filter_upwards [(Limit.boxes D L).1,(Limit.counts D L U mu fin).1] with w hw he
  change (((clean n (observed D L w)).restrict (sector n t)).restrict B) i.val = _
  rw [Measure.restrict_apply i.property,Measure.restrict_apply (i.property.inter mb),
    clean_eq (show Boxes n (observed D L w) from hw)]
  exact he

theorem splitIndependent [F.IsComplete P] {E G : Set ℝ}
    (me : MeasurableSet E) (mg : MeasurableSet G) (dis : Disjoint E G) :
    IndepFun (block E ∘ recordTape D L t) (block G ∘ recordTape D L t) P := by
  choose U hu e using blockRead D L t me
  choose V hv f using blockRead D L t mg
  exact tapeIndependent D ((blockMeas me).comp (recordMeas D L t))
    ((blockMeas mg).comp (recordMeas D L t)) U V
    (fun i j => disjoint_left.mpr fun z h g => disjoint_left.mp dis (hu i z h) (hv j z g)) e f

theorem restrictedOrder {μ ν : FiniteMeasure ℝ} {d : ℝ} (p : Absorption.Scheme)
    (hm : (μ : Measure ℝ) ≤ ν) (hd : 0 < d) (E : Set ℝ) :
    ∀ᵐ w ∂P, ∀ r : ℝ, 0 < r → ∀ x : ℝ,
    field p μ d (block E (recordTape D L t w)) r x ≤ field p ν d (recordTape D L t w) r x := by
  filter_upwards [sparse_history D L] with w hw r hr x
  exact fieldOrder p hm hd Measure.restrict_le_self (hw t) hr x

end CriticalGeometry
