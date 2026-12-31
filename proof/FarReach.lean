import FarStopped
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}

open SheTheorem TopologicalSpace
variable [F.IsComplete P] [F.IsRightContinuous]
  {g : ℝ≥0 → Ω → ℝ → ℝ}

def τ (g : ℝ≥0 → Ω → ℝ → ℝ) (v : ℝ≥0) (n : ℕ) (z : Ω) : WithTop ℝ≥0 :=
  ↑(cut (pathEnergy g) v n z)

theorem hitTime (hg : PredictableField F g) (v : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (τ g v n) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let q := denseSeq ℝ≥0
  have hd : Dense (range q) := denseRange_denseSeq _
  have he : {z | τ g v n z < t} =
      {z : Ω | v < t} ∪ ⋃ i : ℕ, ⋃ (_ : q i < t), {z | (n : ℝ≥0∞) ≤ pathEnergy g (q i) z} := by
    ext z
    simp only [τ,cut,WithTop.coe_lt_coe,mem_union,mem_ofPred_eq,mem_iUnion]
    let S := insert v {r | r ≤ v ∧ (n:ℝ≥0∞) ≤ pathEnergy g r z}
    have hS : S.Nonempty := ⟨v,mem_insert _ _⟩
    rw [csInf_lt_iff (OrderBot.bddBelow S) hS]
    constructor
    · rintro ⟨r,hr,hrt⟩
      rcases mem_insert_iff.mp hr with rfl|h
      · exact Or.inl hrt
      obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hd.exists_between hrt
      exact Or.inr ⟨i,hj,h.2.trans (pathEnergy_mono g z hi.le)⟩
    · rintro (h|⟨i,hi,he⟩)
      · exact ⟨v,mem_insert _ _,h⟩
      by_cases hv : v < t
      · exact ⟨v,mem_insert _ _,hv⟩
      exact ⟨q i,mem_insert_of_mem _ ⟨hi.le.trans (le_of_not_gt hv),he⟩,hi⟩
  rw [he]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
    F.mono hi.le _ (measurableSet_le measurable_const (hg.measurable_pathEnergy (q i))))
  by_cases h : v < t <;> simp [h]

theorem hit_le (v : ℝ≥0) (n : ℕ) : τ g v n ≤ energyStop g n := by
  intro z
  apply le_of_not_gt
  intro h
  obtain ⟨s,hs,he⟩ := (energyStop_lt_iff _ _ _).mp h
  have ub : cut (pathEnergy g) v n z ≤ v := csInf_le (OrderBot.bddBelow _) (mem_insert _ _)
  exact hs.not_ge (csInf_le (OrderBot.bddBelow _)
    (mem_insert_of_mem _ ⟨hs.le.trans ub,he.le⟩))

theorem hit_mem (hg : PredictableField F g) (v : ℝ≥0) (n : ℕ) :
    MemLp (zeroExtendField (stopField (τ g v n) g)) 2 (volume.prod (P.prod volume)) := by
  have h := stopField_memLp (hitTime hg v n) (hg.memLp_energyStop (P:=P) n)
  rw [stopField_stopField (hit_le v n)] at h
  exact h

#print axioms hit_mem
end FarPair
