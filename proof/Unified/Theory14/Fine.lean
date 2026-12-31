import Unified.Theory14.Configuration

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace Unified.Theory14

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure X} [IsProbabilityMeasure ρ]
  {C : Fin n → Ω → ℕ} {r : Fin n → ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem count_atom (hc : ∀ i, Measurable (C i)) (hi : iIndepFun C P)
    (law : ∀ i, P.map (C i) = poissonMeasure (r i)) (k : Fin n → ℕ) :
    P.real (countVec C ⁻¹' {k}) = atom r k := by
  rw [atom_eq, measureReal_def, measureReal_def]
  have h : P.map (countVec C) = Measure.pi (fun i => poissonMeasure (r i)) := by
    unfold countVec
    rw [hi.map_fun_eq_pi_map (fun i => (hc i).aemeasurable)]
    simp_rw [law]
  rw [← h, Measure.map_apply (measurable_pi_iff.mpr hc : Measurable (countVec C))
    (measurableSet_singleton k)]

def before (C : Fin n → Ω → ℕ) (k : Fin n → ℕ) (j : Fin n) : Set Ω :=
  {ω | countVec C ω + Pi.single j 1 = k}

omit [MeasurableSpace Ω] in
theorem before_eq (k : Fin n → ℕ) (j : Fin n) :
    before C k j = if k j = 0 then ∅ else
      countVec C ⁻¹' {Function.update k j (k j - 1)} := by
  ext ω
  unfold before
  split
  · rename_i h
    simp only [mem_ofPred_eq, notMem_empty, iff_false]
    intro he
    have e := congrFun he j
    simp [h] at e
  · rename_i h
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    constructor
    · intro he
      funext i
      have e := congrFun he i
      by_cases hij : i = j
      · subst i
        simp only [Pi.add_apply, Pi.single_eq_same] at e
        rw [Function.update_self, ← e, Nat.add_sub_cancel]
      · simpa [Function.update_of_ne hij, Pi.single_apply, hij, Ne.symm hij] using e
    · intro he
      rw [he]
      funext i
      by_cases hij : i = j
      · subst i
        simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
      · simp [hij]

/-- The two masses are computed from independent counts and an independent
point. No assumption about the new count probabilities is needed. -/
theorem fine_evidence (hc : ∀ i, Measurable (C i)) (hi : iIndepFun C P)
    (law : ∀ i, P.map (C i) = poissonMeasure (r i))
    (s : Finset (Fin n)) (k : Fin n → ℕ) (rate : ℝ≥0)
    (A : Fin n → Set X) (hm : ∀ i ∈ s, MeasurableSet (A i))
    (hd : PairwiseDisjoint (↑s) A) (hp : ∀ i ∈ s, ρ.real (A i) = (r i : ℝ) / rate) :
    CellEvidence (P.real (countVec C ⁻¹' {k}))
      ((P.prod ρ).real (⋃ j ∈ s, before C k j ×ˢ A j)) (∑ j ∈ s, k j) rate := by
  refine Or.inr ⟨n,r,s,k,rfl,count_atom hc hi law k,?_⟩
  have hD : PairwiseDisjoint (↑s) (fun j => before C k j ×ˢ A j) :=
    fun _ hu _ hv h => disjoint_prod.mpr (Or.inr (hd hu hv h))
  have hM (j : Fin n) (hj : j ∈ s) : MeasurableSet (before C k j ×ˢ A j) := by
    refine MeasurableSet.prod ?_ (hm j hj)
    rw [before_eq]
    split
    · exact MeasurableSet.empty
    · exact (measurable_pi_iff.mpr hc : Measurable (countVec C)) (measurableSet_singleton _)
  rw [measureReal_biUnion_finset hD hM]
  apply Finset.sum_congr rfl
  intro j hj
  rw [measureReal_prod_prod, hp j hj, mul_comm, before_eq]
  split
  · simp
  · rw [count_atom hc hi law]

#print axioms fine_evidence
end Unified.Theory14
