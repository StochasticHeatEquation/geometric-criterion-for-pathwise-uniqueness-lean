import Unified.MildWalshRestart
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]

def peak (X : ℝ≥0 → Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) := ⨆ s ≤ t, X s ω

def hit (X : ℝ≥0 → Ω → ℝ≥0∞) (t : ℝ≥0) (b : ℝ≥0∞) (ω : Ω) :=
  Function.hittingBtwn (fun s => X s ω) (Ioi b) 0 t

variable {X : ℝ≥0 → Ω → ℝ≥0∞} {ω : Ω} {t : ℝ≥0} {b : ℝ≥0∞}

omit m in
theorem hit_le (X : ℝ≥0 → Ω → ℝ≥0∞) (t : ℝ≥0) (b : ℝ≥0∞) (ω : Ω) :
    hit X t b ω ≤ t := Function.hittingBtwn_le ..

omit m in
theorem hit_lt {s : ℝ≥0} (hs : s ≤ t) : hit X t b ω < s ↔ ∃ u < s, b < X u ω := by
  rw [hit,Function.hittingBtwn_lt_iff hs]
  simp [mem_Ico,show ∀ u : ℝ≥0, 0 ≤ u from fun _ => bot_le]

omit m in
theorem before_hit (s : ℝ≥0) (hs : s < hit X t b ω) : X s ω ≤ b :=
  le_of_not_gt fun h => (lt_irrefl _ ((hit_lt (hit_le X t b ω)).mpr ⟨s,hs,h⟩))

omit m in
theorem le_hit_val (hc : Continuous (fun s => X s ω)) (h : b < peak X t ω) :
    b ≤ X (hit X t b ω) ω := by
  simp only [peak,lt_iSup_iff] at h
  obtain ⟨s,hs,hb⟩ := h
  have hh : ∃ s ∈ Icc 0 t, X s ω ∈ Ioi b := ⟨s,⟨bot_le,hs⟩,hb⟩
  rw [hit,Function.hittingBtwn_def,ite_eq_left hh]
  exact (closure_minimal (show Icc 0 t ∩ (fun s => X s ω) ⁻¹' Ioi b ⊆
    (fun s => X s ω) ⁻¹' Ici b from fun s hp => (show b < X s ω from hp.2).le)
    (isClosed_Ici.preimage hc)) (csInf_mem_closure ⟨s,⟨bot_le,hs⟩,hb⟩ (OrderBot.bddBelow _))

omit m in
theorem hit_val_le (hc : Continuous (fun s => X s ω)) (hz : X 0 ω = 0) :
    X (hit X t b ω) ω ≤ b := by
  by_cases h : hit X t b ω = 0
  · simp [h,hz]
  have he : hit X t b ω ∈ closure (Iio (hit X t b ω)) := by
    rw [closure_Iio' (show (Iio (hit X t b ω)).Nonempty from ⟨0,bot_lt_iff_ne_bot.mpr h⟩)]
    exact self_mem_Iic
  exact (closure_minimal (show Iio (hit X t b ω) ⊆ (fun s => X s ω) ⁻¹' Iic b from
    fun s hs => before_hit s hs) (isClosed_Iic.preimage hc)) he

def Detect (X : ℝ≥0 → Ω → ℝ≥0∞) :=
  ∀ ω (s : ℝ≥0) (b : ℝ≥0∞), (∃ u < s, b < X u ω) →
    ∃ i, denseSeq ℝ≥0 i < s ∧ b < X (denseSeq ℝ≥0 i) ω

omit m in
theorem detect_cont (hc : ∀ ω, Continuous (fun s => X s ω)) : Detect X := by
  rintro ω s b ⟨u,hu,hb⟩
  exact (denseRange_denseSeq ℝ≥0).exists_mem_open
    (isOpen_Iio.inter (isOpen_Ioi.preimage (hc ω))) ⟨u,hu,hb⟩

omit m in
theorem detect_mono (hm : ∀ ω, Monotone (fun s => X s ω)) : Detect X := by
  rintro ω s b ⟨u,hu,hb⟩
  have hd : Dense (range (denseSeq ℝ≥0)) := denseRange_denseSeq _
  obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hd.exists_between hu
  exact ⟨i,hj,hb.trans_le (hm ω hi.le)⟩

theorem hit_stop [F.IsRightContinuous] (ha : Adapted F X) (hd : Detect X)
    (t : ℝ≥0) (b : ℝ≥0∞) :
    IsStoppingTime F (fun ω => (hit X t b ω : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro s
  simp only [WithTop.coe_lt_coe]
  by_cases hs : s ≤ t
  · have he : {ω | hit X t b ω < s} =
        ⋃ i : ℕ, ⋃ (_ : denseSeq ℝ≥0 i < s), {ω | b < X (denseSeq ℝ≥0 i) ω} := by
      ext ω
      simp only [mem_iUnion,mem_ofPred_eq,hit_lt hs]
      exact ⟨fun h => let ⟨i,hi,hj⟩ := hd ω s b h; ⟨i,hi,hj⟩,
        fun ⟨i,hi,hj⟩ => ⟨_,hi,hj⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
      F.mono hi.le _ (measurableSet_lt measurable_const (ha _))
  · rw [show {ω | hit X t b ω < s} = univ from eq_univ_of_forall fun ω =>
      (hit_le X t b ω).trans_lt (lt_of_not_ge hs)]
    exact MeasurableSet.univ

theorem peak_meas (ha : Adapted F X) (hd : Detect X) (t : ℝ≥0) : Measurable (peak X t) := by
  apply measurable_of_Ioi
  intro b
  have he : peak X t ⁻¹' Ioi b = {ω | b < X t ω} ∪
      ⋃ i : ℕ, ⋃ (_ : denseSeq ℝ≥0 i < t), {ω | b < X (denseSeq ℝ≥0 i) ω} := by
    ext ω
    simp only [peak,mem_preimage,mem_Ioi,lt_iSup_iff,mem_union,mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨u,hu,hb⟩
      rcases hu.eq_or_lt with rfl|hu
      · exact .inl hb
      obtain ⟨i,hi,hj⟩ := hd ω t b ⟨u,hu,hb⟩
      exact .inr ⟨i,hi,hj⟩
    · rintro (hb|⟨i,hi,hj⟩)
      · exact ⟨t,le_rfl,hb⟩
      exact ⟨_,hi.le,hj⟩
  rw [he]
  exact (measurableSet_lt measurable_const ((ha t).mono (F.le t) le_rfl)).union
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const ((ha _).mono (F.le _) le_rfl))

end Unified.Tail
