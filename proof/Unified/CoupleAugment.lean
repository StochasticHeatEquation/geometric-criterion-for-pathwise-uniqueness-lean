import Unified.CoupleHistory

/-! Completion and right continuity of the two-coordinate history. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} {D : MeasurableSpace Δ} {H N U : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}


@[instance_reducible] def augment (Q : Measure Δ) (D : MeasurableSpace Δ) : MeasurableSpace Δ where
  MeasurableSet' S := ∃ T, MeasurableSet[D] T ∧ S =ᵐ[Q] T
  measurableSet_empty := ⟨∅,@MeasurableSet.empty _ D,.refl _ _⟩
  measurableSet_compl := by
    rintro S ⟨T,hT,he⟩
    refine ⟨Tᶜ,hT.compl,?_⟩
    filter_upwards [he] with z hz
    exact not_congr hz
  measurableSet_iUnion := by
    intro S h
    choose T hT he using h
    refine ⟨⋃ i, T i,MeasurableSet.iUnion hT,?_⟩
    filter_upwards [ae_all_iff.mpr he] with z hz
    exact mem_iUnion.trans ((exists_congr hz).trans mem_iUnion.symm)

variable [Q.IsComplete]

omit [IsProbabilityMeasure Q] in
lemma augment_le (hl : D ≤ d) : augment Q D ≤ d := by
  rintro S ⟨T,hT,he⟩
  rw [← symmDiff_symmDiff_cancel_left T S]
  exact (hl _ hT).symmDiff (measurableSet_of_null (measure_symmDiff_eq_zero_iff.mpr he.symm))

def Joining.augmented (j : Joining P N Q X Y) (F : Filtration ℝ≥0 m) : Filtration ℝ≥0 d where
  seq t := augment Q (history X Y (F t))
  mono' := by
    rintro s t hst S ⟨T,hT,he⟩
    have hm : history X Y (F s) ≤ history X Y (F t) :=
      sup_le_sup (MeasurableSpace.comap_mono (F.mono hst)) (MeasurableSpace.comap_mono (F.mono hst))
    exact ⟨T,hm _ hT,he⟩
  le' t := augment_le (sup_le ((MeasurableSpace.comap_mono (F.le t)).trans j.left.measurable.comap_le)
    ((MeasurableSpace.comap_mono (F.le t)).trans j.right.measurable.comap_le))

abbrev Joining.joint (j : Joining P N Q X Y) (F : Filtration ℝ≥0 m) :=
  (j.augmented F).rightCont

instance Joining.complete (j : Joining P N Q X Y) (F : Filtration ℝ≥0 m) :
    (j.joint F).IsComplete Q := by
  constructor
  intro S hS t
  apply (j.augmented F).le_rightCont t
  refine ⟨∅,@MeasurableSet.empty _ (history X Y (F t)),?_⟩
  filter_upwards [show ∀ᵐ z ∂Q, z ∉ S by simpa [ae_iff] using hS] with z hz
  exact iff_of_false hz (notMem_empty _)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem Joining.left_past (j : Joining P N Q X Y) (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    @Measurable Δ Ω (j.joint F t) (F t) X := by
  intro A hA
  apply (j.augmented F).le_rightCont t
  exact ⟨_,(le_sup_left : (F t).comap X ≤ history X Y (F t)) _ ⟨A,hA,rfl⟩,.refl _ _⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem Joining.right_past (j : Joining P N Q X Y) (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    @Measurable Δ Ω (j.joint F t) (F t) Y := by
  intro A hA
  apply (j.augmented F).le_rightCont t
  exact ⟨_,(le_sup_right : (F t).comap Y ≤ history X Y (F t)) _ ⟨A,hA,rfl⟩,.refl _ _⟩

end Unified.Couple
