import Unified.Theory14.EventCounts

open MeasureTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Events

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {σ τ υ : Ω → WithTop ℝ≥0} {B : Set (Domain Ω)}

/-- A version measurable in the original (possibly incomplete) past.
Truncating the test time only affects inputs outside the given window. -/
theorem past_stopped (D : MarkedPRM a P F) (A : Window a) (t : ℝ≥0)
    (ha : ∀ p ∈ A.carrier, p.1 ≤ t)
    (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ) (hb : MeasurableSet[predSpace F] B) :
    ∃ W : Ω → List Point, Measurable[F t] W ∧ W =ᵐ[P] stopped D.N A.carrier σ τ B := by
  let Q (ω : Ω) := {p : Point | (min p.1 t,p.2) ∈ gate σ τ B ω}
  refine ⟨fun ω => select (Q ω) (counted D A ω),?_,?_⟩
  · have hc := counted_past D A t ha
    have hg := gate_pred hs ht hb
    let : MeasurableSpace Ω := F t
    let c (p : Ω × Point) : Iic t := ⟨min p.2.1 t,min_le_right p.2.1 t⟩
    have hm : Measurable c := (measurable_snd.fst.min measurable_const).subtype_mk
    have hu := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      (hm.prodMk measurable_fst)
    apply select_meas hc
    simpa only [preimage,mem_inter_iff,mem_prod,mem_univ,and_true,Q,gate,mem_ofPred_eq,c,
      Function.comp_def] using (hu.prodMk measurable_snd.snd) hg
  · filter_upwards [counted_eq D A,records_ae D A] with ω he h
    rw [he]
    apply Ordered.unique (h.1.select (Q ω)).ordered (h.1.select (gate σ τ B ω)).ordered
    intro p
    rw [(h.1.select (Q ω)).mem,(h.1.select (gate σ τ B ω)).mem]
    by_cases hp : p ∈ A.carrier
    · simp [Q,min_eq_left (ha p hp)]
    · simp [hp]

omit m in
theorem split_at {N : Ω → Measure Point} {A : Set Point} {ω : Ω}
    (h : Records (N ω) A (read (N ω) A)) (h₁ : σ ω ≤ τ ω) (h₂ : τ ω ≤ υ ω) :
    stopped N A σ υ B ω = stopped N A σ τ B ω ++ stopped N A τ υ B ω := by
  have hleft := h.select (gate σ τ B ω)
  have hright := h.select (gate τ υ B ω)
  apply Ordered.unique (h.select (gate σ υ B ω)).ordered
  · refine List.pairwise_append.mpr ⟨hleft.ordered,hright.ordered,?_⟩
    intro p hp q hq
    have htp := ((stopped_mem h p).mp hp).2.2.1
    have htq := ((stopped_mem h q).mp hq).2.1
    exact WithTop.coe_lt_coe.mp (lt_of_le_of_lt htp htq)
  · intro p
    change p ∈ stopped N A σ υ B ω ↔ _
    simp only [List.mem_append,stopped_mem h]
    by_cases ht : (p.1 : WithTop ℝ≥0) ≤ τ ω
    · simp only [ht,ht.trans h₂,not_lt.mpr ht,true_and,false_and,and_false,or_false]
    · have hg := lt_of_not_ge ht
      simp only [ht,hg,h₁.trans_lt hg,true_and,false_and,and_false,false_or]

theorem split_ae (D : MarkedPRM a P F) (A : Window a) :
    ∀ᵐ ω ∂P, ∀ (σ τ υ : Ω → WithTop ℝ≥0) (B : Set (Domain Ω)), σ ω ≤ τ ω → τ ω ≤ υ ω →
      stopped D.N A.carrier σ υ B ω =
        stopped D.N A.carrier σ τ B ω ++ stopped D.N A.carrier τ υ B ω := by
  filter_upwards [records_ae D A] with ω h σ τ υ B hs ht using split_at h.1 hs ht

end Unified.Theory14.Events
