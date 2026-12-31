import Actual.Cylinder
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def piece (A : ι → NoiseSet) (s : ι → Bool) : NoiseSet where
  carrier := {x | (∃ i, x ∈ (A i).carrier) ∧ ∀ i, x ∈ (A i).carrier ↔ s i = true}
  measurable := by
    have he : {x | (∃ i, x ∈ (A i).carrier) ∧ ∀ i, x ∈ (A i).carrier ↔ s i = true} =
        (⋃ i, (A i).carrier) ∩ ⋂ i, (if s i then (A i).carrier else (A i).carrierᶜ) := by
      ext x
      simp only [mem_inter_iff,mem_iUnion,mem_iInter,mem_ofPred_eq]
      exact and_congr_right fun _ => forall_congr' fun i => by cases s i <;> simp
    rw [he]
    apply (MeasurableSet.iUnion fun i => (A i).measurable).inter
    apply MeasurableSet.iInter
    intro i
    split
    · exact (A i).measurable
    exact (A i).measurable.compl
  nonnegTime x hx := by
    obtain ⟨i,h⟩ := hx.1
    exact (A i).nonnegTime x h
  finiteVolume := ne_top_of_le_ne_top (b:=∑ i, volume (A i).carrier)
    (ENNReal.sum_ne_top.mpr (fun i _ => (A i).finiteVolume))
    ((measure_mono (s:={x | (∃ i, x ∈ (A i).carrier) ∧ ∀ i, x ∈ (A i).carrier ↔ s i = true})
      (t:=⋃ i, (A i).carrier) fun _ h => mem_iUnion.mpr h.1).trans
      (measure_iUnion_fintype_le _ _))

omit [DecidableEq ι] in
theorem disjoint_piece (A : ι → NoiseSet) : Pairwise (fun s t =>
    Disjoint (piece A s).carrier (piece A t).carrier) := by
  intro s t h
  refine disjoint_left.mpr fun x hx hy => h (funext fun i => ?_)
  simpa using (hx.2 i).symm.trans (hy.2 i)

omit [DecidableEq ι] in
theorem has_piece (A : ι → NoiseSet) {x : Plane} (i : ι) (hx : x ∈ (A i).carrier) :
    ∃ s, x ∈ (piece A s).carrier := by
  classical
  exact ⟨fun i => decide (x ∈ (A i).carrier),⟨i,hx⟩,fun i => by simp⟩

theorem split_size {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (U : (ι → Bool) → Set E) (hu : Pairwise (fun s t => Disjoint (U s) (U t)))
    (hm : ∀ s, MeasurableSet (U s)) (hf : ∀ s, ν (U s) ≠ ∞)
    (r : (ι → Bool) → Prop) [DecidablePred r] (S : Set E)
    (hs : ∀ x, x ∈ S ↔ ∃ s, r s ∧ x ∈ U s) :
    ν.real S = ∑ s, if r s then ν.real (U s) else 0 := by
  let V := fun s => if r s then U s else ∅
  have h (s) : V s ⊆ U s := by by_cases hr : r s <;> simp [V,hr]
  have hd : Pairwise (Function.onFun Disjoint V) :=
    fun s t hst => (hu hst).mono (h s) (h t)
  have he : S = ⋃ s, V s := by
    ext x
    simp only [hs,mem_iUnion]
    exact exists_congr fun s => by by_cases hr : r s <;> simp [V,hr]
  rw [he,measureReal_iUnion_fintype hd
    (fun s => by by_cases hr : r s <;> simp [V,hr,hm])
    (fun s => ne_top_of_le_ne_top (hf s) (measure_mono (h s)))]
  exact Finset.sum_congr rfl fun s _ => by by_cases hr : r s <;> simp [V,hr]

theorem piece_cov (A : ι → NoiseSet) (i j : ι) :
    volume.real ((A i).carrier ∩ (A j).carrier) =
      ∑ s : ι → Bool, if s i ∧ s j then volume.real (piece A s).carrier else 0 := by
  refine split_size volume _ (disjoint_piece A) (fun s => (piece A s).measurable)
    (fun s => (piece A s).finiteVolume) _ _ ?_
  intro x
  constructor
  · intro hx
    obtain ⟨s,hs⟩ := has_piece A i hx.1
    exact ⟨s,⟨(hs.2 i).mp hx.1,(hs.2 j).mp hx.2⟩,hs⟩
  rintro ⟨s,⟨hi,hj⟩,hs⟩
  exact ⟨(hs.2 i).mpr hi,(hs.2 j).mpr hj⟩

end SHEClosed.Actual.Tight
