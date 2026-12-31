import CMRecordEdit

/-! Causality on every configuration finite in the editing band.
The measurable map on prefixes is the very same map applied to the
restricted counting measure. No future information is needed. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Unified.Theory11
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} (B : Window a)

variable {p : Point} {ν : Measure Point} {f : Point → Point}

def seen (t : ℝ≥0) := {p : Point | p.1 ≤ t}

theorem seen_meas (t : ℝ≥0) : MeasurableSet (seen t) :=
  measurableSet_le measurable_fst measurable_const

theorem first_seen (ht : ν B.carrier ≠ ∞) (t : ℝ≥0) :
    first B p (ν.restrict (seen t)) ↔ first B p ν ∧ p ∈ seen t := by
  have hf : (ν.restrict (seen t)) B.carrier ≠ ∞ :=
    ne_top_of_le_ne_top ht (Measure.restrict_le_self B.carrier)
  by_cases hp : p ∈ seen t
  · have sub : through B p ⊆ seen t := fun _ h => h.2.trans hp
    unfold first
    rw [Measure.restrict_apply (through_meas B p),inter_eq_self_of_subset_left sub,
      Measure.restrict_apply (measurableSet_singleton p),inter_eq_self_of_subset_left
        (singleton_subset_iff.mpr hp)]
    simp [ht,hf,hp]
  · have hz : (ν.restrict (seen t)) {p} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton p),
        disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hp),measure_empty]
    simp [first,hp,hz]

theorem chosen_seen (ht : ν B.carrier ≠ ∞) (t : ℝ≥0) :
    chosen B (ν.restrict (seen t)) = (chosen B ν).restrict (seen t) := by
  have e : topSet B (ν.restrict (seen t)) = topSet B ν ∩ seen t := by
    ext p;exact first_seen B ht t
  rw [chosen,chosen,Measure.restrict_restrict (top_meas B _),e,inter_assoc,inter_self,
    Measure.restrict_restrict (seen_meas t),inter_comm]

theorem rest_seen (ht : ν B.carrier ≠ ∞) (t : ℝ≥0) :
    rest B (ν.restrict (seen t)) = (rest B ν).restrict (seen t) := by
  have e : (topSet B (ν.restrict (seen t)))ᶜ ∩ seen t = seen t ∩ (topSet B ν)ᶜ := by
    ext p
    change (¬ first B p (ν.restrict (seen t))) ∧ p ∈ seen t ↔
      p ∈ seen t ∧ ¬ first B p ν
    rw [first_seen B ht]
    tauto
  rw [rest,rest,Measure.restrict_restrict (top_meas B _).compl,e,
    Measure.restrict_restrict (seen_meas t)]

theorem causal (hf : Measurable f) (time : ∀ p, (f p).1 = p.1)
    (ht : ν B.carrier ≠ ∞) (t : ℝ≥0) :
    act B f (ν.restrict (seen t)) = (act B f ν).restrict (seen t) := by
  have e : f ⁻¹' seen t = seen t := by ext p; simp [seen,time]
  rw [act,act,chosen_seen B ht,rest_seen B ht,Measure.restrict_add,
    Measure.restrict_map hf (seen_meas t),e]

theorem unchanged (hf : Measurable f) (pres : preserves B f)
    (ν : Measure Point) {S : Set Point} (hs : MeasurableSet S) (hd : Disjoint S B.carrier) :
    act B f ν S = ν S := by
  by_cases h : ∃ p, first B p ν
  · obtain ⟨p,hp⟩ := h
    have hn : p ∉ S := fun h => disjoint_left.mp hd h hp.2.1
    have hn' : f p ∉ S := fun h => disjoint_left.mp hd h (pres p hp.2.1).1
    have e := congrArg (fun μ : Measure Point => μ S) (split B ν)
    rw [chosen_single B hp] at e
    change (rest B ν + Measure.dirac p) S = ν S at e
    rw [add_apply,Measure.dirac_apply' _ hs,indicator_of_notMem hn] at e
    rw [act_one B hp hf,add_apply,Measure.dirac_apply' _ hs,indicator_of_notMem hn']
    exact e
  · rw [act_none B h]

end DotCM.Gate
#check @DotCM.Gate.seen_meas
#print axioms DotCM.Gate.seen_meas
#check @DotCM.Gate.first_seen
#print axioms DotCM.Gate.first_seen
#check @DotCM.Gate.chosen_seen
#print axioms DotCM.Gate.chosen_seen
#check @DotCM.Gate.rest_seen
#print axioms DotCM.Gate.rest_seen
#check @DotCM.Gate.causal
#print axioms DotCM.Gate.causal
#check @DotCM.Gate.unchanged
#print axioms DotCM.Gate.unchanged
