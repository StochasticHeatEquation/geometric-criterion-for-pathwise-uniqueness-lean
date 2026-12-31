import CMFirstGate

/-! Select a single earliest point with unit count. No disintegration
and no choice of a point from an uncountable family is used. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Unified.Theory11
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} (B : Window a)

variable {p q : Point} {ν : Measure Point}

theorem first_insert (hp : p ∈ B.carrier) :
    first B p (ν + Measure.dirac p) ↔ ν B.carrier ≠ ∞ ∧ ν (through B p) = 0 := by
  have ht : p ∈ through B p := ⟨hp,le_rfl⟩
  unfold first
  rw [add_apply,add_apply,add_apply,
    Measure.dirac_apply_of_mem hp,Measure.dirac_apply_of_mem ht,
    Measure.dirac_apply_of_mem (mem_singleton p)]
  constructor
  · rintro ⟨h,_,e,_⟩
    have h0 : ν (through B p) = 0 := by
      exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (e.trans (zero_add _).symm)
    exact ⟨fun he => h (by rw [he,top_add]),h0⟩
  · rintro ⟨h,he⟩
    have hz := measure_mono_null (singleton_subset_iff.mpr ht) he
    exact ⟨ENNReal.add_ne_top.mpr ⟨h,ENNReal.one_ne_top⟩,hp,by simp [he],by simp [hz]⟩

def without (ν : Measure Point) (p : Point) := ν.restrict {p}ᶜ

theorem split_first (h : first B p ν) : without ν p + Measure.dirac p = ν := by
  have h1 : ν.restrict {p} = Measure.dirac p := by
    rw [Measure.restrict_singleton,h.2.2.2,one_smul]
  rw [without,← h1,add_comm,Measure.restrict_add_restrict_compl (measurableSet_singleton p)]

theorem first_single (hp : first B p ν) (hq : first B q ν) : p = q := by
  by_contra he
  have h2 : ν ({p} ∪ {q}) = 1 + 1 := by
    rw [measure_union (disjoint_singleton.mpr he) (measurableSet_singleton q),hp.2.2.2,hq.2.2.2]
  have hle : ν ({p} ∪ {q}) ≤ 1 := by
    rcases le_total p.1 q.1 with h|h
    · exact (measure_mono (union_subset (singleton_subset_iff.mpr
        (show p ∈ through B q from ⟨hp.2.1,h⟩)) (singleton_subset_iff.mpr
        (show q ∈ through B q from ⟨hq.2.1,le_rfl⟩)))).trans_eq hq.2.2.1
    · exact (measure_mono (union_subset (singleton_subset_iff.mpr
        (show p ∈ through B p from ⟨hp.2.1,le_rfl⟩)) (singleton_subset_iff.mpr
        (show q ∈ through B p from ⟨hq.2.1,h⟩)))).trans_eq hp.2.2.1
  rw [h2] at hle
  norm_num at hle

def topSet (ν : Measure Point) := {p | first B p ν}
def chosen (ν : Measure Point) := ν.restrict (topSet B ν)
def rest (ν : Measure Point) := ν.restrict (topSet B ν)ᶜ

theorem top_meas (ν : Measure Point) : MeasurableSet (topSet B ν) :=
  measurable_prodMk_right (first_meas B)

theorem top_single (hp : first B p ν) : topSet B ν = {p} := by
  ext q
  exact ⟨fun h => first_single B h hp,fun h => (mem_singleton_iff.mp h).symm ▸ hp⟩

theorem chosen_single (hp : first B p ν) : chosen B ν = Measure.dirac p := by
  rw [chosen,top_single B hp,Measure.restrict_singleton,hp.2.2.2,one_smul]

theorem chosen_none (h : ¬ ∃ p, first B p ν) : chosen B ν = 0 := by
  have e : topSet B ν = ∅ := eq_empty_of_forall_notMem fun p hp => h ⟨p,hp⟩
  rw [chosen,e,Measure.restrict_empty]

theorem choose_count (ν : Measure Point) (S : Set Point) : chosen B ν S ≠ ∞ := by
  by_cases h : ∃ p, first B p ν
  · obtain ⟨p,hp⟩ := h
    rw [chosen_single B hp]
    exact measure_ne_top _ _
  · simp [chosen_none B h]

theorem split (ν : Measure Point) : rest B ν + chosen B ν = ν := by
  rw [rest,chosen,add_comm,Measure.restrict_add_restrict_compl (top_meas B ν)]

theorem chosen_meas : Measurable (chosen B) := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  let V := {z : Measure Point × Point | z.2 ∈ S ∧ first B z.2 z.1}
  have mv : MeasurableSet V := (measurable_snd hs).inter (measurable_swap (first_meas B))
  convert read_meas B measurable_id mv using 1
  funext ν
  change chosen B ν S = read B ν (S ∩ topSet B ν)
  by_cases h : ν B.carrier = ∞
  · have hn : ¬ ∃ p, first B p ν := fun ⟨_,hp⟩ => hp.1 h
    simp [chosen_none B hn,read,h]
  · have sub : S ∩ topSet B ν ⊆ B.carrier := fun p hp => hp.2.2.1
    rw [read,ite_eq_right h,inter_eq_self_of_subset_left sub,chosen,Measure.restrict_apply hs]

theorem rest_meas : Measurable (rest B) := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  convert ((Measure.measurable_coe hs).sub
    ((Measure.measurable_coe hs).comp (chosen_meas B))) using 1
  funext ν
  have he := congrArg (fun μ : Measure Point => μ S) (split B ν)
  change rest B ν S + chosen B ν S = ν S at he
  change rest B ν S = ν S - chosen B ν S
  rw [← he,ENNReal.add_sub_cancel_right (choose_count B ν S)]

end DotCM.Gate
#check @DotCM.Gate.first_insert
#print axioms DotCM.Gate.first_insert
#check @DotCM.Gate.split_first
#print axioms DotCM.Gate.split_first
#check @DotCM.Gate.first_single
#print axioms DotCM.Gate.first_single
#check @DotCM.Gate.top_meas
#print axioms DotCM.Gate.top_meas
#check @DotCM.Gate.top_single
#print axioms DotCM.Gate.top_single
#check @DotCM.Gate.chosen_single
#print axioms DotCM.Gate.chosen_single
#check @DotCM.Gate.chosen_none
#print axioms DotCM.Gate.chosen_none
#check @DotCM.Gate.choose_count
#print axioms DotCM.Gate.choose_count
#check @DotCM.Gate.split
#print axioms DotCM.Gate.split
#check @DotCM.Gate.chosen_meas
#print axioms DotCM.Gate.chosen_meas
#check @DotCM.Gate.rest_meas
#print axioms DotCM.Gate.rest_meas
