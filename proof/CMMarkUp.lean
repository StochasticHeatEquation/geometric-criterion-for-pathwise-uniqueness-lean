import CMBandLaw
import CMCausalMark

/-! The one-sided version used by the source equation is the identity
unless a low first mark is present. It is causal and its law is
dominated by twice the true configuration law. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable (a : Index) {c u v z : ℝ}

def low (c : ℝ) (hc : 1 < c) : Set (Measure Point) :=
  {ν | ∃ p, first (band a c hc) p ν ∧ rank a c p.2.2 < 1/2}

theorem low_meas (hc : 1 < c) : MeasurableSet (low a c hc) := by
  let S := {p : Point | rank a c p.2.2 < 1/2}
  have ms : MeasurableSet S := measurableSet_lt ((rank_meas a c).comp measurable_snd.snd)
    measurable_const
  let B := band a c hc
  have e : low a c hc = {ν | chosen B ν S = 1} := by
    ext ν
    constructor
    · rintro ⟨p,hp,hr⟩
      change chosen B ν S = 1
      rw [chosen_single B hp,Measure.dirac_apply_of_mem (show p ∈ S from hr)]
    · intro h
      change chosen B ν S = 1 at h
      by_cases hx : ∃ p, first B p ν
      · obtain ⟨p,hp⟩ := hx
        refine ⟨p,hp,?_⟩
        by_contra hn
        rw [chosen_single B hp,Measure.dirac_apply' _ ms,
          indicator_of_notMem (show p ∉ S from hn)] at h
        exact zero_ne_one h
      · simp [chosen_none B hx] at h
  rw [e]
  exact measurableSet_eq_fun ((Measure.measurable_coe ms).comp (chosen_meas B)) measurable_const

def upward (c : ℝ) (hc : 1 < c) (ν : Measure Point) :=
  if ν ∈ low a c hc then edit a c hc ν else ν

theorem upward_meas (hc : 1 < c) : Measurable (upward a c hc) :=
  Measurable.ite (low_meas a hc) (edit_meas a hc) measurable_id

theorem upward_causal (hc : 1 < c) {ν : Measure Point}
    (ht : ν (band a c hc).carrier ≠ ∞) (t : ℝ≥0) :
    upward a c hc (ν.restrict (seen t)) = (upward a c hc ν).restrict (seen t) := by
  let B := band a c hc
  let ν' := ν.restrict (seen t)
  have hcoin : edit a c hc ν' = (edit a c hc ν).restrict (seen t) :=
    causal B (band_intensity a hc).measurable (fun _ => rfl) ht t
  by_cases h : ν' ∈ low a c hc
  · have hh : ν ∈ low a c hc := by
      obtain ⟨p,hp,hr⟩ := h
      exact ⟨p,((first_seen B ht t).mp hp).1,hr⟩
    rw [upward,ite_eq_left h,upward,ite_eq_left hh]
    exact hcoin
  rw [upward,ite_eq_right h,upward]
  split
  · rename_i h'
    obtain ⟨p,hp,hr⟩ := h'
    have hn : ¬ ∃ q, first B q ν' := by
      rintro ⟨q,hq⟩
      have he := first_single B hp ((first_seen B ht t).mp hq).1
      exact h ⟨q,hq,he ▸ hr⟩
    exact (act_none B hn (switch a c)).symm.trans hcoin
  · rfl

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

theorem upward_domination (hc : 1 < c) {S : Set (Measure Point)} (hs : MeasurableSet S) :
    ((P.map D.N).map (upward a c hc)) S ≤ 2 * (P.map D.N) S := by
  have h := edit_law a D hc
  have sub : upward a c hc ⁻¹' S ⊆ (edit a c hc ⁻¹' S) ∪ S := by
    intro ν hν
    change upward a c hc ν ∈ S at hν
    unfold upward at hν
    split at hν
    · exact Or.inl hν
    · exact Or.inr hν
  rw [Measure.map_apply (upward_meas a hc) hs,two_mul]
  exact (measure_mono sub).trans ((measure_union_le _ _).trans_eq
    (by rw [h.measure_preimage hs.nullMeasurableSet]))

theorem upward_ac (hc : 1 < c) :
    (P.map D.N).map (upward a c hc) ≪ P.map D.N := by
  intro S hs
  apply measure_mono_null (subset_toMeasurable (P.map D.N) S)
  apply nonpos_iff_eq_zero.mp
  refine (upward_domination a D hc (measurableSet_toMeasurable _ _)).trans_eq ?_
  rw [measure_toMeasurable,hs,mul_zero]

end DotCM.Gate
#check @DotCM.Gate.low_meas
#print axioms DotCM.Gate.low_meas
#check @DotCM.Gate.upward_meas
#print axioms DotCM.Gate.upward_meas
#check @DotCM.Gate.upward_causal
#print axioms DotCM.Gate.upward_causal
#check @DotCM.Gate.upward_domination
#print axioms DotCM.Gate.upward_domination
#check @DotCM.Gate.upward_ac
#print axioms DotCM.Gate.upward_ac
