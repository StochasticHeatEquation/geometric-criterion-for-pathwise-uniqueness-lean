import Unified.Theory14.Levels

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
namespace Unified.Theory14.Levels

variable {Z : Type*} [mz : MeasurableSpace Z] {Ω X : Type}
  [m : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Measure X} [IsProbabilityMeasure ρ] {L : Levels Z} {N : Ω → Z}
  {r : ℕ} {i : Fin (L.dim r)} {rate : ∀ t, Fin (L.dim t) → ℝ≥0}

def counts (L : Levels Z) (N : Ω → Z) (t : ℕ) (j : Fin (L.dim t)) (ω : Ω) :=
  L.obs t (N ω) j

/-- The insertion rule is specified only on counts, with no terminal-state
law. At a finer level the new point hits a subcell with its relative mass. -/
structure Split (P : Measure Ω) (ρ : Measure X) (L : Levels Z) (N : Ω → Z)
    (rate : ∀ t, Fin (L.dim t) → ℝ≥0) (r : ℕ) (i : Fin (L.dim r)) where
  new : Ω × X → Z
  measurable : Measurable new
  coarse : ∀ᵐ p ∂P.prod ρ, L.obs r (new p) = L.obs r (N p.1) + Pi.single i 1
  pieces : ∀ t (h : r ≤ t), ∃ (s : Finset (Fin (L.dim t))) (A : Fin (L.dim t) → Set X),
    (∀ v, (∑ j ∈ s, v j) = L.read h v i) ∧
    (∀ j ∈ s, MeasurableSet (A j)) ∧ PairwiseDisjoint (↑s) A ∧
    (∀ j ∈ s, ρ.real (A j) = (rate t j : ℝ) / rate r i) ∧
    ∀ᵐ p ∂P.prod ρ, (∃ j ∈ s, p.2 ∈ A j) ∧
      ∀ j ∈ s, p.2 ∈ A j → L.obs t (new p) = L.obs t (N p.1) + Pi.single j 1

theorem split_evidence (hN : Measurable N)
    (hi : ∀ t, iIndepFun (L.counts N t) P)
    (law : ∀ t j, P.map (L.counts N t j) = poissonMeasure (rate t j))
    (D : Split P ρ L N rate r i)
    (k : Fin (L.dim r) → ℕ) (B : Set Z) (hb : B ∈ L.cyl r) :
    CellEvidence
      (((P.restrict ((L.obs r ∘ N) ⁻¹' {k + Pi.single i 1})).map N).real B)
      ((((P.prod ρ).restrict (((L.obs r ∘ N) ∘ Prod.fst) ⁻¹' {k})).map D.new).real B)
      (k i + 1) (rate r i) := by
  have mb : MeasurableSet B := (L.cyl_gen r).ge _ (MeasurableSpace.measurableSet_generateFrom hb)
  let a : Fin (L.dim r) → ℕ := k + Pi.single i 1
  obtain ⟨t, h, v, eq⟩ : ∃ t, r ≤ t ∧ ∃ v, ∀ z, L.obs r z = a →
      (z ∈ B ↔ L.obs t z = v) := by
    rcases hb with rfl | ⟨t,h,v,rfl⟩
    · exact ⟨r,le_rfl,a,fun z hz => iff_of_true (mem_univ _) hz⟩
    · exact ⟨t,h,v,fun _ _ => Iff.rfl⟩
  have e (z : Z) : (z ∈ B ∧ L.obs r z = a) ↔ L.obs t z = v ∧ L.read h v = a := by
    constructor
    · rintro ⟨hz,ha⟩
      have ht := (eq z ha).mp hz
      exact ⟨ht, by rw [← ht, L.agree, ha]⟩
    · rintro ⟨ht,hv⟩
      have ha : L.obs r z = a := by rw [← L.agree h z, ht, hv]
      exact ⟨(eq z ha).mpr ht,ha⟩
  have f (p : Ω × X) (hp : L.obs r (D.new p) = L.obs r (N p.1) + Pi.single i 1) :
      (D.new p ∈ B ∧ L.obs r (N p.1) = k) ↔ L.obs t (D.new p) = v ∧ L.read h v = a := by
    rw [← e, hp]
    exact and_congr_right fun _ => ⟨fun he => by rw [he], fun he => add_right_cancel he⟩
  rw [measureReal_def, measureReal_def, Measure.map_apply hN mb, Measure.map_apply D.measurable mb,
    Measure.restrict_apply (hN mb), Measure.restrict_apply (D.measurable mb)]
  by_cases hv : L.read h v = a
  · obtain ⟨s,A,sum,hm,hd,hp,ha⟩ := D.pieces t h
    have hc (j : Fin (L.dim t)) : Measurable (L.counts N t j) :=
      (measurable_pi_apply j).comp ((L.obs_meas t).comp hN)
    have E := fine_evidence hc (hi t) (law t) s v (rate r i) A hm hd hp
    rw [sum v, hv, show a i = k i + 1 by simp [a]] at E
    have old : N ⁻¹' B ∩ (L.obs r ∘ N) ⁻¹' {a} = countVec (L.counts N t) ⁻¹' {v} := by
      ext ω
      exact (e (N ω)).trans (and_iff_left hv)
    have new : D.new ⁻¹' B ∩ ((L.obs r ∘ N) ∘ Prod.fst) ⁻¹' {k} =ᵐ[P.prod ρ]
        ⋃ j ∈ s, before (L.counts N t) v j ×ˢ A j := by
      filter_upwards [D.coarse, ha] with p hc' ha'
      refine (f p hc').trans ?_
      rw [and_iff_left hv]
      simp only [mem_iUnion, mem_prod]
      constructor
      · intro he
        obtain ⟨j,hj,hmj⟩ := ha'.1
        exact ⟨j,hj,(ha'.2 j hj hmj).symm.trans he,hmj⟩
      · rintro ⟨j,hj,hb',hmj⟩
        exact (ha'.2 j hj hmj).trans hb'
    rw [old, measure_congr new]
    exact E
  · left
    constructor
    · have old : N ⁻¹' B ∩ (L.obs r ∘ N) ⁻¹' {a} = ∅ := by
        ext ω
        exact iff_of_false (fun he => hv ((e (N ω)).mp he).2) (notMem_empty _)
      rw [old, measure_empty, ENNReal.toReal_zero]
    · have new : D.new ⁻¹' B ∩ ((L.obs r ∘ N) ∘ Prod.fst) ⁻¹' {k} =ᵐ[P.prod ρ] (∅ : Set (Ω × X)) := by
        filter_upwards [D.coarse] with p hc'
        exact (iff_of_false (fun he => hv ((f p hc').mp he).2) (notMem_empty _))
      rw [measure_congr new, measure_empty, ENNReal.toReal_zero]

#print axioms split_evidence
end Unified.Theory14.Levels
