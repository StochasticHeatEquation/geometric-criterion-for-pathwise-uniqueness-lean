import L44.Physical
import Unified.TimeRestart
import Unified.MildShiftPRM

/-! Shift and concatenate at deterministic cuts on the original probability
space. The past includes the cut. Only strictly positive local times are
read from the shifted predictable field. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}


abbrev restart (F : Filtration ℝ≥0 m) (l : ℝ≥0) :=
  Shift.filtration (τ := fun _ => l) (isStoppingTime_const F l)

abbrev later {E : Type*} (l : ℝ≥0) (w : ℝ≥0 → E) (s : ℝ≥0) := w (l+s)

def appendAt {E : Type*} (l : ℝ≥0) (w z : ℝ≥0 → E) (t : ℝ≥0) :=
  if l < t then z (t-l) else w t

theorem earlier {E : Type*} {l t : ℝ≥0} (w z : ℝ≥0 → E) (ht : t ≤ l) :
    appendAt l w z t = w t := ite_eq_right (not_lt.mpr ht)

theorem after_cut {E : Type*} {s : ℝ≥0} (l : ℝ≥0) (w z : ℝ≥0 → E) (hs : 0 < s) :
    appendAt l w z (l+s) = z s := by
  rw [appendAt,ite_eq_left (lt_add_of_pos_right _ hs),add_tsub_cancel_left]

omit [IsProbabilityMeasure P] in
theorem append_adapted {l : ℝ≥0} {X Z : ℝ≥0 → Law Ω}
    (hx : Adapted F X) (hz : Adapted (restart F l) Z) :
    Adapted F (appendAt l X Z) := by
  intro t
  rcases le_or_gt t l with h|h
  · rw [earlier X Z h]
    exact hx t
  have h' := hz (t-l)
  rw [restart,Shift.const,add_tsub_cancel_of_le h.le] at h'
  rw [appendAt,ite_eq_left h]
  exact h'

omit [IsProbabilityMeasure P] in
theorem later_multiplier (l : ℝ≥0) (hc : Multiplier F U c L) :
    Multiplier (restart F l) U (later l c) L :=
  ⟨Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) hc.pred,
    hc.nonneg,fun t => hc.bound (l+t),fun t => hc.supp (l+t)⟩

def rewind (l : ℝ≥0) (z : Ω) (p : ℝ≥0 × Ω) :=
  if l < p.1 then (p.1-l,p.2) else (0,z)

omit [IsProbabilityMeasure P] in
theorem rewind_meas (F : Filtration ℝ≥0 m) (l : ℝ≥0) (z : Ω) :
    Measurable[F.predictable,(restart F l).predictable] (rewind l z) := by
  rw [measurable_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A _
    change MeasurableSet[F.predictable] ((rewind l z) ⁻¹' ({0} ×ˢ A))
    by_cases h : z ∈ A
    · have e : (rewind l z) ⁻¹' ({0} ×ˢ A) = (Ioi l ×ˢ (univ : Set Ω))ᶜ := by
        ext p
        by_cases h' : l < p.1
        · simp [rewind,h',(tsub_pos_of_lt h').ne']
        simp [rewind,h',h]
      rw [e]
      exact (measurableSet_predictable_Ioi_prod (@MeasurableSet.univ Ω (F l))).compl
    have e : (rewind l z) ⁻¹' ({0} ×ˢ A) = ∅ := by
      ext p
      by_cases h' : l < p.1
      · simp [rewind,h',(tsub_pos_of_lt h').ne']
      simp [rewind,h',h]
    rw [e]
    exact @MeasurableSet.empty _ F.predictable
  intro b A hA
  change MeasurableSet[F.predictable] ((rewind l z) ⁻¹' (Ioi b ×ˢ A))
  have e : (rewind l z) ⁻¹' (Ioi b ×ˢ A) = Ioi (l+b) ×ˢ A := by
    ext p
    by_cases h' : l < p.1
    · simp [rewind,h',lt_tsub_iff_right,add_comm b l]
    have hb' : ¬ l+b < p.1 := fun h => h' (lt_of_le_of_lt le_self_add h)
    simp [rewind,h',hb']
  rw [e]
  rw [restart,Shift.const] at hA
  exact measurableSet_predictable_Ioi_prod hA

include P in
theorem append_predictable {l : ℝ≥0} (hu' : PredictableField F u)
    (hv : PredictableField (restart F l) v) :
    PredictableField F (appendAt l u v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure P
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (Picard.predictable_time (F := F)).comp measurable_fst
  have hr : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      v (rewind l z p.1).1 (rewind l z p.1).2 p.2) :=
    Measurable.comp hv (((rewind_meas F l z).comp measurable_fst).prodMk measurable_snd)
  have he : (fun p : (ℝ≥0 × Ω) × ℝ => appendAt l u v p.1.1 p.1.2 p.2) =
      (fun p => if l < p.1.1 then v (rewind l z p.1).1 (rewind l z p.1).2 p.2
        else u p.1.1 p.1.2 p.2) := by
    funext p
    by_cases h : l < p.1.1 <;> simp only [appendAt,rewind,h,ite_true,ite_false ]
  unfold PredictableField
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const ht) hr hu'

def shiftBox (l : ℝ≥0) (p : ℝ≥0 × ℝ) : ℝ≥0 × ℝ := (l+p.1,p.2)

theorem shiftBox_embed (l : ℝ≥0) : MeasurableEmbedding (shiftBox l) := by
  apply Continuous.measurableEmbedding (by unfold shiftBox; fun_prop)
  rintro ⟨s,x⟩ ⟨t,y⟩ he
  simpa [shiftBox] using he

theorem shiftBox_image (l : ℝ≥0) {A : Set (ℝ≥0 × ℝ)} (hA : MeasurableSet A) :
    timeSpace (shiftBox l '' A) = timeSpace A := by
  have : SigmaFinite ((volume : Measure ℝ).comap NNReal.toReal) :=
    SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  rw [timeSpace,Measure.prod_apply_symm ((shiftBox_embed l).measurableSet_image.mpr hA),
    Measure.prod_apply_symm hA]
  apply lintegral_congr
  intro y
  have hj := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  rw [hj.comap_apply,hj.comap_apply]
  have h : NNReal.toReal '' ((fun x => (x,y)) ⁻¹' (shiftBox l '' A)) =
      ((l:ℝ) + ·) '' (NNReal.toReal '' ((fun x => (x,y)) ⁻¹' A)) := by
    ext x
    constructor
    · rintro ⟨s,⟨⟨t,z⟩,ht,he⟩,rfl⟩
      simp only [shiftBox,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨_,⟨(s,y),hs,rfl⟩,rfl⟩
  rw [h,image_add_left,measure_preimage_add]

theorem translate_box (l h : ℝ≥0) :
    (box h univ).map (shiftBox l) =
      (box (l+h) univ).restrict {p : ℝ≥0 × ℝ | l < p.1} := by
  ext A hA
  have hB : MeasurableSet {p : ℝ≥0 × ℝ | l < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have he := (shiftBox_embed l).measurable
  rw [Measure.map_apply he hA,box,Measure.restrict_apply (he hA),
    ← shiftBox_image l ((he hA).inter (measurableSet_Ioc.prod MeasurableSet.univ)),
    Measure.restrict_apply hA,box,Measure.restrict_apply (hA.inter hB)]
  congr 1
  ext ⟨t,x⟩
  constructor
  · rintro ⟨⟨s,y⟩,⟨hs,⟨hs0,hsh⟩,_⟩,e⟩
    simp only [shiftBox,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    have hlt := lt_add_of_pos_right l hs0
    exact ⟨⟨hs,hlt⟩,⟨lt_of_le_of_lt bot_le hlt,add_le_add_right hsh _⟩,trivial⟩
  rintro ⟨⟨hA',ht⟩,⟨_,hth⟩,_⟩
  change l < t at ht
  have heq : shiftBox l (t-l,x) = (t,x) := by simp [shiftBox,add_tsub_cancel_of_le ht.le]
  exact ⟨(t-l,x),⟨show shiftBox l (t-l,x) ∈ A by rwa [heq],
    ⟨tsub_pos_of_lt ht,tsub_le_iff_left.mpr hth⟩,trivial⟩,heq⟩

omit [IsProbabilityMeasure P] in
theorem append_order {l h : ℝ≥0} {w : ℝ≥0 → Ω → ℝ → ℝ}
    (ho : stripOrder P l u v) (hn : stripOrder P h w (later l v)) :
    stripOrder P (l+h) (appendAt l u w) v := by
  have hl : (box (l+h) univ).restrict {p : ℝ≥0 × ℝ | p.1 ≤ l} = box l univ := by
    rw [box,Measure.restrict_restrict (measurableSet_le measurable_fst measurable_const),box]
    congr 1
    ext p
    simp only [mem_inter_iff,mem_ofPred_eq,mem_prod,mem_Ioc]
    exact ⟨fun e => ⟨⟨e.2.1.1,e.1⟩,e.2.2⟩,fun e => ⟨e.1.2,⟨e.1.1,e.1.2.trans le_self_add⟩,e.2⟩⟩
  filter_upwards [ho,hn] with ω old new
  let E := fun p : ℝ≥0 × ℝ => 0 ≤ appendAt l u w p.1 ω p.2 ∧
    appendAt l u w p.1 ω p.2 ≤ v p.1 ω p.2
  have hp : ∀ᵐ p ∂(box (l+h) univ).restrict {p | p.1 ≤ l}, E p := by
    rw [hl]
    filter_upwards [old,ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p e h
    unfold E
    rw [earlier u w h.1.2]
    exact e
  have hf : ∀ᵐ p ∂(box (l+h) univ).restrict {p | l < p.1}, E p := by
    rw [← translate_box,(shiftBox_embed l).ae_map_iff]
    filter_upwards [new,ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p e h
    simp only [E,shiftBox,after_cut l u w h.1.1]
    exact e
  filter_upwards [(ae_restrict_iff' (measurableSet_le measurable_fst measurable_const)).mp hp,
    (ae_restrict_iff' (measurableSet_lt measurable_const measurable_fst)).mp hf] with p a b
  exact (le_or_gt p.1 l).elim a b

omit [IsProbabilityMeasure P] in
theorem square_of_order (hp : PredictableField F u) (ho : stripOrder P T u v)
    (hs : Square P T univ v) : Square P T univ u := by
  filter_upwards [ho,hs] with ω h h'
  have hm : Measurable (vecTest u ω) := (vec_meas (H := u) hp).comp measurable_prodMk_left
  refine h'.mono hm.aestronglyMeasurable ?_
  filter_upwards [h] with p e
  simp only [vecTest,Real.norm_eq_abs,abs_of_nonneg e.1,abs_of_nonneg (e.1.trans e.2)]
  exact e.2

end Unified.DotTakeover.L44
