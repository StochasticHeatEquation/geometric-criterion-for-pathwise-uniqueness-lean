import DrivenOrder

/- From disjoint Poisson counts to independence of the two restrictions,
including overlapping test windows within each restriction. -/
open MeasureTheory Set Filter Unified Unified.Stable ProbabilityTheory
open scoped NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index}
    {I J : Type*}

theorem independentBlocks [Fintype I] [Fintype J] (D : MarkedPRM a P F)
    (U : I → Window a) (V : J → Window a)
    (sep : ∀ i j, Disjoint (U i).carrier (V j).carrier) :
    IndepFun (fun w i => D.count (U i) w) (fun w j => D.count (V j) w) P := by
  classical
  let W : (I → Prop) ⊕ (J → Prop) → Window a := Sum.elim (Shift.atom U) (Shift.atom V)
  have cross (p : I → Prop) (q : J → Prop) :
      Disjoint (Shift.atom U p).carrier (Shift.atom V q).carrier := by
    apply disjoint_left.mpr
    intro z h g
    obtain ⟨i,hi⟩ := mem_iUnion.mp h.1
    obtain ⟨j,hj⟩ := mem_iUnion.mp g.1
    exact disjoint_left.mp (sep i j) hi hj
  have dis : Pairwise (fun i j => Disjoint (W i).carrier (W j).carrier) := by
    rintro (i|i) (j|j) h
    · exact Shift.atom_disjoint U (fun e => h (congrArg Sum.inl e))
    · exact cross i j
    · exact (cross j i).symm
    · exact Shift.atom_disjoint V (fun e => h (congrArg Sum.inr e))
  let A : Set ((I → Prop) ⊕ (J → Prop)) := range Sum.inl
  let B : Set ((I → Prop) ⊕ (J → Prop)) := range Sum.inr
  have e : Disjoint A B := by
    apply disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    cases h
  have z := (Shift.disjointCounts D W dis).indepFun_set A B e (fun _ => D.measurable _)
  let f (v : A → ℕ) := Shift.recover (ι:=I) (fun i => v ⟨Sum.inl i,i,rfl⟩)
  let g (v : B → ℕ) := Shift.recover (ι:=J) (fun j => v ⟨Sum.inr j,j,rfl⟩)
  exact (z.comp (show Measurable f from .of_discrete) (show Measurable g from .of_discrete)).congr
    (Shift.recover_count D U).symm (Shift.recover_count D V).symm

@[instance_reducible]
noncomputable def finiteReads (f : I → Ω → ℝ≥0∞) (s : Finset I) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun w (i : s) => f i w) inferInstance

omit m in
theorem readMono (f : I → Ω → ℝ≥0∞) : Monotone (finiteReads f) := by
  intro s t h
  let : MeasurableSpace Ω := finiteReads f t
  have a : Measurable[finiteReads f t] (fun w (i : t) => f i w) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_iff.mpr (fun i : s =>
    (measurable_pi_apply (⟨i.val,h i.property⟩ : t)).comp a)).comap_le

theorem readsIndependent {f : I → Ω → ℝ≥0∞} {g : J → Ω → ℝ≥0∞}
    (mf : ∀ i, Measurable (f i)) (mg : ∀ j, Measurable (g j))
    (ind : ∀ (s : Finset I) (t : Finset J),
      IndepFun (fun w (i : s) => f i w) (fun w (j : t) => g j w) P) :
    Indep (⨆ s, finiteReads f s) (⨆ t, finiteReads g t) P := by
  classical
  have a (s : Finset I) : finiteReads f s ≤ m :=
    (measurable_pi_iff.mpr (fun i : s => mf i)).comap_le
  have b (t : Finset J) : finiteReads g t ≤ m :=
    (measurable_pi_iff.mpr (fun j : t => mg j)).comap_le
  refine indep_iSup_of_monotone (fun s => ?_) a (iSup_le b) (readMono f)
  exact (indep_iSup_of_monotone (fun t => (ind s t).symm) b (a s) (readMono g)).symm

noncomputable def tapeEval (M : Ω → SHEClosed.Actual.Driven.Tape)
    (U : {U : Set Point // MeasurableSet U}) (w : Ω) := (M w : Measure Point) U.val

omit m in
theorem tapeMeas (M : Ω → SHEClosed.Actual.Driven.Tape) :
    Measurable[⨆ s, finiteReads (tapeEval M) s] M := by
  classical
  let : MeasurableSpace Ω := ⨆ s, finiteReads (tapeEval M) s
  suffices Measurable (fun w => (M w : Measure Point)) from this.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro U mu
  let i : {U : Set Point // MeasurableSet U} := ⟨U,mu⟩
  let s : Finset {U : Set Point // MeasurableSet U} := {i}
  have e : Measurable (fun w (j : s) => tapeEval M j w) :=
    Measurable.of_comap_le (le_iSup (finiteReads (tapeEval M)) s)
  exact (measurable_pi_apply (⟨i,Finset.mem_singleton_self _⟩ : s)).comp e


open SHEClosed.Actual.Driven

theorem tapeIndependent (D : MarkedPRM a P F) {M N : Ω → Tape}
    (mM : Measurable M) (mN : Measurable N)
    (U V : {U : Set Point // MeasurableSet U} → Window a)
    (sep : ∀ i j, Disjoint (U i).carrier (V j).carrier)
    (l : ∀ i, tapeEval M i =ᵐ[P] fun w => (D.count (U i) w : ℝ≥0∞))
    (r : ∀ j, tapeEval N j =ᵐ[P] fun w => (D.count (V j) w : ℝ≥0∞)) :
    IndepFun M N P := by
  have m (H : Ω → Tape) (mh : Measurable H) (i) : Measurable (tapeEval H i) :=
    (Measure.measurable_coe i.property).comp mh.subtypeVal
  refine indep_of_indep_of_le (readsIndependent (m M mM) (m N mN) ?_)
    (tapeMeas M).comap_le (tapeMeas N).comap_le
  intro s t
  have e := independentBlocks D (fun i : s => U i) (fun j : t => V j) fun i j => sep i j
  have ms : Measurable (fun f : s → ℕ => fun i => (f i : ℝ≥0∞)) := .of_discrete
  have mt : Measurable (fun f : t → ℕ => fun i => (f i : ℝ≥0∞)) := .of_discrete
  exact (e.comp ms mt).congr
    ((ae_all_iff.mpr fun i : s => l i).mono fun w hw => funext fun i => (hw i).symm)
    ((ae_all_iff.mpr fun i : t => r i).mono fun w hw => funext fun i => (hw i).symm)

end CriticalGeometry
