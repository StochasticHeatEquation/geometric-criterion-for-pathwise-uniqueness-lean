import Unified.Theory11.ObservedPRM14
import Unified.Theory11.ExternalPath14

open MeasureTheory ProbabilityTheory Filter Set Unified.Stable Unified.Tail
open SHEG14.Selected Unified.Theory14.Source
open scoped NNReal ENNReal
noncomputable section
namespace SHEG14.V8
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {n : ℕ} {N : Ω → Measure Point} {c : Windows n → Ω → ℕ}

theorem Observed.atom_law (g : Observed (rate n) P F N) :
    Law n P F N (fun A => countOn N A.val) where
  eval := g.eval
  meas A := g.measurable A.property.1
  version A := g.version A.property.1 A.property.2
  poisson A := g.count_law A.property.1 A.property.2
  disjoint k A hd := g.count_disjoint k (fun i => (A i).val)
    (fun i => (A i).property.1) (fun i => (A i).property.2) hd
  past t A ht := g.count_past t A.property.1 A.property.2 ht
  independent t := indep_of_indep_of_le_right (g.future t)
    (iSup_le fun A => (Observed.count_future N t A.val.property.1
      A.val.property.2 A.property).comap_le)

/-- A different count version on each window gives the same future observations
modulo completion. There is no intersection over all window exceptional sets. -/
theorem observed_le (g : Law n P F N c) (t : ℝ≥0) :
    observedFuture (rate n) N t ≤ SHEUnified.G20Desc.augmented P (SHEG14.Selected.future c t) := by
  unfold observedFuture
  apply iSup_le
  intro B
  let A : Windows n := ⟨B.val,B.property.1,B.property.2.1⟩
  have hc : Measurable[SHEG14.Selected.future c t] (c A) :=
    Measurable.of_comap_le (le_iSup (fun i :
      {U : Windows n // ∀ p ∈ U.val, t < p.1} =>
        MeasurableSpace.comap (c i.val) inferInstance) ⟨A,B.property.2.2⟩)
  rw [← measurable_iff_comap_le]
  intro U hU
  have hcast : Measurable[SHEG14.Selected.future c t] (fun ω => (c A ω : ℝ≥0∞)) :=
    hit_embedding.measurable.comp hc
  refine ⟨(fun ω => (c A ω : ℝ≥0∞)) ⁻¹' U,hcast hU,?_⟩
  filter_upwards [g.version A] with ω hω
  change N ω A.val ∈ U ↔ (c A ω : ℝ≥0∞) ∈ U
  rw [hω]

theorem raw_of_counted [F.IsComplete P] (g : Law n P F N c) :
    Observed (rate n) P F N := by
  refine ⟨g.eval,?_,?_,?_,?_⟩
  · intro B hm hf
    let A : Windows n := ⟨B,hm,hf⟩
    change P.map (fun ω => N ω A.val) =
      (poissonMeasure (rate n A.val).toNNReal).map (fun j : ℕ => (j:ℝ≥0∞))
    calc
      _ = P.map ((fun j : ℕ => (j : ℝ≥0∞)) ∘ c A) := Measure.map_congr (g.version A)
      _ = (P.map (c A)).map (fun j : ℕ => (j : ℝ≥0∞)) :=
        (Measure.map_map hit_embedding.measurable (g.meas A)).symm
      _ = _ := by rw [g.poisson A]
  · intro k B hm hf hd
    let A : Fin k → Windows n := fun i => ⟨B i,hm i,hf i⟩
    have hc : iIndepFun (fun i ω => (c (A i) ω : ℝ≥0∞)) P :=
      (g.disjoint k A hd).comp (fun _ (j : ℕ) => (j : ℝ≥0∞))
        (fun _ => hit_embedding.measurable)
    refine hc.congr ?_
    intro i
    filter_upwards [g.version (A i)] with ω hω
    exact hω.symm
  · intro t B hm hf hp
    exact past_eval g t ⟨B,hm,hf⟩ hp
  · intro t
    rw [Indep_iff]
    intro A B ha hb
    obtain ⟨U,hU,he⟩ := observed_le g t B hb
    have hAB : A ∩ B =ᵐ[P] A ∩ U := by
      filter_upwards [he] with ω hw
      exact and_congr_right fun _ => hw
    rw [measure_congr hAB,measure_congr he]
    exact (Indep_iff _ _ _).mp (g.independent t) A U ha hU

theorem observed_iff_law [F.IsComplete P] :
    Observed (rate n) P F N ↔ ∃ c, Law n P F N c :=
  ⟨fun g => ⟨_,g.atom_law⟩,fun ⟨_,h⟩ => raw_of_counted h⟩

end SHEG14.V8
