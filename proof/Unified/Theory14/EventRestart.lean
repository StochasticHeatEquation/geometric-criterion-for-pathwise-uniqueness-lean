import Unified.Theory14.EventPast

open MeasureTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Events

def prefixTo (t : ℝ≥0) := select {p : Point | p.1 ≤ t}

theorem mem_prefix (l : List Point) (t : ℝ≥0) (p : Point) :
    p ∈ prefixTo t l ↔ p ∈ l ∧ p.1 ≤ t := by
  classical
  simp [prefixTo,select]

theorem eventually_full (l : List Point) : ∃ k : ℕ, ∀ n : ℕ, k ≤ n → prefixTo n l = l := by
  classical
  obtain ⟨s,hs⟩ := (l.finite_toSet.image Prod.fst).bddAbove
  obtain ⟨k,hk⟩ := exists_nat_ge s
  refine ⟨k,fun n hn => List.filter_eq_self.mpr ?_⟩
  intro p hp
  exact decide_eq_true (show p.1 ≤ (n : ℝ≥0) from
    (hs (mem_image_of_mem Prod.fst hp)).trans (hk.trans (by exact_mod_cast hn)))

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {σ τ : Ω → WithTop ℝ≥0} {B : Set (Domain Ω)}

theorem eventual_meas {E : Type*} [MeasurableSpace E] {Z : Ω → E} {V : ℝ≥0 → Ω → E}
    (h : ∀ t, Measurable[F t] (V t)) (he : ∀ ω, ∃ k : ℕ, ∀ n : ℕ, k ≤ n → V n ω = Z ω) :
    Measurable[⨆ t, F t] Z := by
  intro S hS
  have eq : Z ⁻¹' S = ⋃ k : ℕ, ⋂ n : ℕ, ⋂ (_ : k ≤ n), (V n ⁻¹' S) := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_iInter]
    obtain ⟨k,hk⟩ := he ω
    exact ⟨fun g => ⟨k,fun n hn => by rwa [hk n hn]⟩,
      fun ⟨j,hj⟩ => by simpa only [hk _ (le_max_left k j)] using hj _ (le_max_right k j)⟩
  rw [eq]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => (le_iSup F (n : ℝ≥0)) _ (h n hS)

omit m in
theorem prefix_full {t : ℝ≥0} {N : Ω → Measure Point} {A : Set Point} {ω : Ω}
    (h : Records (N ω) A (read (N ω) A)) (he : τ ω ≤ (t : WithTop ℝ≥0)) :
    prefixTo t (stopped N A σ τ B ω) = stopped N A σ τ B ω := by
  classical
  apply List.filter_eq_self.mpr
  intro p hp
  have hx := ((stopped_mem h p).mp hp).2.2.1
  exact decide_eq_true (WithTop.coe_le_coe.mp (hx.trans he))

variable [F.IsComplete P] (D : MarkedPRM a P F) (A : Window a)
    (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ) (hb : MeasurableSet[predSpace F] B)
include hs ht hb

theorem prefix_adapted (t : ℝ≥0) :
    Measurable[F t] (fun ω => prefixTo t (stopped D.N A.carrier σ τ B ω)) := by
  let C : Window a :=
    ⟨A.carrier ∩ {p | p.1 ≤ t},A.measurable.inter (measurableSet_le measurable_fst measurable_const),
      ne_top_of_le_ne_top A.finite (measure_mono inter_subset_left)⟩
  obtain ⟨W,hw,he⟩ := past_stopped D C t (fun p hp => hp.2) hs ht hb
  have hx : (fun ω => prefixTo t (stopped D.N A.carrier σ τ B ω)) =ᵐ[P] W := by
    filter_upwards [he,stopped_ae D A,stopped_ae D C] with ω he ha hc
    rw [he]
    apply Ordered.unique ((ha σ τ B).select {p | p.1 ≤ t}).ordered (hc σ τ B).ordered
    intro p
    simp only [((ha σ τ B).select {p | p.1 ≤ t}).mem,(hc σ τ B).mem,C,mem_inter_iff,
      mem_ofPred_eq]
    tauto
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hw hS)
  filter_upwards [hx] with ω he
  exact iff_of_eq (congrArg (fun l => l ∈ S) he)

/-- With the usual completeness hypothesis the *actual* stopped list
is observable at τ, including τ = ∞ and windows unbounded in time. -/
theorem observed_at_stop :
    Measurable[ht.measurableSpace] (stopped D.N A.carrier σ τ B) := by
  have hp := prefix_adapted D A hs ht hb
  intro S hS
  refine ⟨eventual_meas hp (fun ω => eventually_full _) hS,fun t => ?_⟩
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((hp t hS).inter (ht t))
  filter_upwards [records_ae D A] with ω h
  simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq]
  by_cases he : τ ω ≤ (t : WithTop ℝ≥0)
  · rw [prefix_full h.1 he]
  · exact ⟨fun x => (he x.2).elim,fun x => (he x.2).elim⟩

/-- Predictable marks may also depend on the sample. The finite sum is observable at τ. -/
theorem sum_at_stop {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
    {g : Domain Ω → E} (hg : Measurable[predSpace F] g) :
    Measurable[ht.measurableSpace] (fun ω =>
      ((stopped D.N A.carrier σ τ B ω).map (fun p => g ((p.1,ω),p.2))).sum) := by
  let L := stopped D.N A.carrier σ τ B
  let V (t : ℝ≥0) (ω : Ω) :=
    ((prefixTo t (L ω)).map (fun p => g ((min p.1 t,ω),p.2))).sum
  have hv (t : ℝ≥0) : Measurable[F t] (V t) := by
    have hp := prefix_adapted D A hs ht hb t
    let : MeasurableSpace Ω := F t
    let c (p : Ω × Point) : Iic t := ⟨min p.2.1 t,min_le_right p.2.1 t⟩
    have hc : Measurable c := (measurable_snd.fst.min measurable_const).subtype_mk
    have hu := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      (hc.prodMk measurable_fst)
    exact sum_meas hp (hg.comp (hu.prodMk measurable_snd.snd))
  have full (ω : Ω) (t : ℝ≥0) (he : prefixTo t (L ω) = L ω) :
      V t ω = ((L ω).map (fun p => g ((p.1,ω),p.2))).sum := by
    unfold V
    rw [he]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hle := ((mem_prefix (L ω) t p).mp (he.symm ▸ hp : p ∈ prefixTo t (L ω))).2
    rw [min_eq_left hle]
  intro S hS
  refine ⟨eventual_meas hv ?_ hS,fun t => ?_⟩
  · intro ω
    obtain ⟨k,hk⟩ := eventually_full (L ω)
    exact ⟨k,fun n hn => full ω n (hk n hn)⟩
  · apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((hv t hS).inter (ht t))
    filter_upwards [records_ae D A] with ω h
    simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq]
    by_cases he : τ ω ≤ (t : WithTop ℝ≥0)
    · rw [full ω t (prefix_full h.1 he)]
    · exact ⟨fun x => (he x.2).elim,fun x => (he x.2).elim⟩

end Unified.Theory14.Events
