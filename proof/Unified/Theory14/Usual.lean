import Unified.Theory14.SourceMean

/-! Null augmentation and right limits adapted from Actual.Augment
and Actual.Usual at 0fab9adc54a82d28d8ccf9f74da9679beb8f42db. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source.Lift

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

/-- Add every ambient null set to a sub-σ-field, retaining all events agreeing
almost surely with its events. The ambient measure need not be complete here. -/
@[instance_reducible]
def aug {Ω : Type*} {m : MeasurableSpace Ω} (P : @Measure Ω m) (G : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' s := ∃ t, MeasurableSet[G] t ∧ s =ᵐ[P] t
  measurableSet_empty := ⟨∅,MeasurableSet.empty,by exact ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro s ⟨t,ht,he⟩
    exact ⟨tᶜ,ht.compl,he.compl⟩
  measurableSet_iUnion := by
    intro f h
    choose t ht he using h
    refine ⟨_,MeasurableSet.iUnion ht,?_⟩
    filter_upwards [ae_all_iff.mpr he] with x hx
    simp only [mem_iUnion]
    exact exists_congr fun i => hx i

theorem aug_le {G : MeasurableSpace Ω} (hg : G ≤ m) [P.IsComplete] : aug P G ≤ m := by
  rintro s ⟨t,ht,he⟩
  let : MeasurableSpace Ω := m
  exact (show NullMeasurableSet s P from ⟨t,hg t ht,he⟩).measurable_of_complete

theorem le_aug (P : Measure Ω) (G : MeasurableSpace Ω) : G ≤ aug P G :=
  fun s hs => ⟨s,hs,ae_of_all _ fun _ => Iff.rfl⟩

theorem aug_mono {G H : MeasurableSpace Ω} (h : G ≤ H) : aug P G ≤ aug P H := by
  rintro s ⟨t,ht,he⟩
  exact ⟨t,h _ ht,he⟩

theorem aug_meas {E : Type*} [MeasurableSpace E] {f g : Ω → E} {G : MeasurableSpace Ω}
    (hg : Measurable[G] g) (he : f =ᵐ[P] g) : Measurable[aug P G] f := by
  intro s hs
  exact ⟨_,hg hs,he.preimage _⟩

theorem aug_indep {G H : MeasurableSpace Ω} (h : Indep G H P) :
    Indep (aug P G) (aug P H) P := by
  rw [Indep_iff] at *
  rintro s t ⟨s',hs,he⟩ ⟨t',ht,he'⟩
  rw [measure_congr he,measure_congr he',measure_congr (he.inter he'),h _ _ hs ht]

variable [P.IsComplete]

def completed (P : Measure Ω) [P.IsComplete] (G : Filtration ℝ≥0 m) : Filtration ℝ≥0 m where
  seq t := aug P (G t)
  mono' _ _ h := aug_mono (G.mono h)
  le' t := aug_le (G.le t)

def usual (P : Measure Ω) [P.IsComplete] (G : Filtration ℝ≥0 m) :=
  (completed P G).rightCont

instance usual_rc (G : Filtration ℝ≥0 m) : (usual P G).IsRightContinuous := by
  unfold usual
  infer_instance

instance usual_complete (G : Filtration ℝ≥0 m) : (usual P G).IsComplete P where
  measurableSet_of_null := by
    intro s hs t
    apply (completed P G).le_rightCont t
    refine ⟨∅,@MeasurableSet.empty Ω (G t),?_⟩
    filter_upwards [show ∀ᵐ ω ∂P, ω ∉ s from by simpa [ae_iff] using hs] with ω hw
    simp [hw]

theorem le_usual (G : Filtration ℝ≥0 m) : G ≤ usual P G :=
  fun t => (le_aug P (G t)).trans ((completed P G).le_rightCont t)

end Unified.Theory14.Source.Lift
