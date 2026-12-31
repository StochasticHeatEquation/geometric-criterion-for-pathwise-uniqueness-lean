import Unified.Local17.BandVisits

/-! Strict passage is observable on a dense set plus the terminal time.
For a weak inequality stop at the running infimum. This also includes
a left limit at the threshold immediately before a positive jump. -/
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Bands

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {H : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {z : ℝ}

def below (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (z : ℝ) (w : Ω) : WithTop ℝ≥0 :=
  sInf {u | ∃ t : ℝ≥0, ↑t = u ∧ t ≤ T ∧ H t w < z}

omit m in
theorem below_lt {t : ℝ≥0} {w : Ω} :
    below H T z w < t ↔ ∃ s : ℝ≥0, s < t ∧ s ≤ T ∧ H s w < z := by
  rw [below,sInf_lt_iff]
  exact ⟨fun ⟨_,⟨s,rfl,h⟩,e⟩ => ⟨s,WithTop.coe_lt_coe.mp e,h⟩,
    fun ⟨s,e,h⟩ => ⟨s,⟨s,rfl,h⟩,WithTop.coe_lt_coe.mpr e⟩⟩

omit m in
theorem below_le {w : Ω} :
    below H T z w ≤ T ↔ ∃ s ≤ T, H s w < z := by
  constructor
  · intro h
    obtain ⟨s,_,hs,e⟩ := below_lt.mp (h.trans_lt (WithTop.coe_lt_coe.mpr (lt_add_one T)))
    exact ⟨s,hs,e⟩
  · rintro ⟨s,hs,e⟩
    exact (sInf_le (show (s : WithTop ℝ≥0) ∈ {u | ∃ t : ℝ≥0, ↑t = u ∧ t ≤ T ∧ H t w < z}
      from ⟨s,rfl,hs,e⟩)).trans (WithTop.coe_le_coe.mpr hs)

theorem below_stop (ad : Adapted F H)
    (reg : ∀ᵐ w ∂P, IsRightContinuous (fun s => H s w)) (T : ℝ≥0) (z : ℝ) :
    IsStoppingTime F (below H T z) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let q := denseSeq ℝ≥0
  have me (s : ℝ≥0) : MeasurableSet[F t] {w | s < t ∧ s ≤ T ∧ H s w < z} := by
    by_cases h : s < t
    · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (F.mono h.le _ (measurableSet_lt (ad s) measurable_const)))
    · simp [h]
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P)
    ((me T).union (MeasurableSet.iUnion fun j => me (q j)))
  filter_upwards [reg] with w hw
  simp only [mem_ofPred_eq,mem_union,mem_iUnion,below_lt]
  constructor
  · rintro ⟨s,hs,le,l⟩
    rcases le.eq_or_lt with rfl | h
    · exact .inl ⟨hs,le_rfl,l⟩
    have ev : ∀ᶠ r in 𝓝[>] s, H r w < z := (hw s).eventually (gt_mem_nhds l)
    obtain ⟨u,hu,inc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
    obtain ⟨j,hj⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_min (show s < u from hu) (lt_min hs h)))
    obtain ⟨e,a,b⟩ := (show q j < u ∧ q j < t ∧ q j < T by
      simpa only [q,lt_min_iff] using hj.2)
    exact .inr ⟨j,a,b.le,inc ⟨hj.1,e⟩⟩
  · rintro (h|⟨j,h⟩)
    · exact ⟨T,h⟩
    · exact ⟨q j,h⟩

def floorStop (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (z : ℝ) (w : Ω) : WithTop ℝ≥0 :=
  ⨆ n : ℕ, below H T (z+1/(n+1:ℝ)) w

theorem floor_stop (ad : Adapted F H)
    (reg : ∀ᵐ w ∂P, IsRightContinuous (fun s => H s w)) (T : ℝ≥0) (z : ℝ) :
    IsStoppingTime F (floorStop H T z) := by
  intro t
  rw [show {w | floorStop H T z w ≤ t} = ⋂ n : ℕ, {w | below H T (z+1/(n+1:ℝ)) w ≤ t}
    by ext w; simp only [mem_ofPred_eq,mem_iInter,floorStop,iSup_le_iff]]
  exact MeasurableSet.iInter fun n => below_stop ad reg T (z+1/(n+1:ℝ)) t

omit m in
theorem floor_le {w : Ω} :
    floorStop H T z w ≤ T ↔ ∀ ε : ℝ, 0 < ε → ∃ s ≤ T, H s w < z+ε := by
  simp only [floorStop,iSup_le_iff,below_le]
  constructor
  · intro h ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    obtain ⟨s,hs,e⟩ := h n
    exact ⟨s,hs,e.trans (by linarith)⟩
  · exact fun h n => h _ (by positivity)

omit m in
theorem floor_closed {w : Ω} {s : ℝ≥0} (hs : s ≤ T) (h : H s w ≤ z) :
    floorStop H T z w ≤ T :=
  floor_le.mpr fun _ he => ⟨s,hs,h.trans_lt (lt_add_of_pos_right _ he)⟩

/- The first time of strict passage has no overshoot. -/
omit m in
theorem below_at {w : Ω} (rc : IsRightContinuous (fun t => H t w))
    (nd : noDown T (fun t => H t w)) (start : z < H 0 w)
    (hit : below H T z w ≤ T) :
    ∃ t ≤ T, below H T z w = t ∧ H t w = z := by
  obtain ⟨t,e⟩ := WithTop.ne_top_iff_exists.mp (hit.trans_lt (WithTop.coe_lt_top T)).ne
  have ht := WithTop.coe_le_coe.mp (e.le.trans hit)
  have first (s : ℝ≥0) (hs : s ≤ T) (l : H s w < z) : t ≤ s := by
    apply WithTop.coe_le_coe.mp
    exact e.le.trans (sInf_le (show (s : WithTop ℝ≥0) ∈
      {u | ∃ r : ℝ≥0, ↑r = u ∧ r ≤ T ∧ H r w < z} from ⟨s,rfl,hs,l⟩))
  refine ⟨t,ht,e.symm,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨b,hb,inc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((rc t).eventually (lt_mem_nhds h))
    obtain ⟨s,hs,le,l⟩ := below_lt.mp (e.ge.trans_lt (WithTop.coe_lt_coe.mpr hb))
    rcases (first s le l).eq_or_lt with rfl | lt
    · exact h.not_ge l.le
    · exact l.not_ge (show z < H s w from inc ⟨lt,hs⟩).le
  · by_contra! h
    have pt : 0 < t := pos_of_ne_zero (by intro a; rw [a] at h; exact start.not_ge h.le)
    have := nhdsLT_neBot_of_exists_lt ⟨0,pt⟩
    obtain ⟨s,hs,l⟩ := ((show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin).and
      (nd t ht z h)).exists
    exact hs.not_ge (first s (hs.le.trans ht) l)

/- Continuous traces attain the running minimum on the closed window. -/
omit m in
theorem floor_continuous {w : Ω} (cc : Continuous (fun t => H t w)) :
    floorStop H T z w ≤ T ↔ ∃ s ≤ T, H s w ≤ z := by
  refine ⟨fun hit => ?_,fun ⟨s,hs,h⟩ => floor_closed hs h⟩
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0:ℝ≥0) ≤ T from bot_le)) cc.continuousOn
  refine ⟨s,hs.2,le_of_not_gt fun h => ?_⟩
  obtain ⟨t,ht,lt⟩ := floor_le.mp hit _ (sub_pos.mpr h)
  exact (show H s w ≤ H t w from hmin (show t ∈ Icc 0 T from ⟨bot_le,ht⟩)).not_gt
    (by linarith)

end Unified.Local17.Bands

#check Unified.Local17.Bands.below
#print axioms Unified.Local17.Bands.below
#check Unified.Local17.Bands.below_lt
#print axioms Unified.Local17.Bands.below_lt
#check Unified.Local17.Bands.below_le
#print axioms Unified.Local17.Bands.below_le
#check Unified.Local17.Bands.below_stop
#print axioms Unified.Local17.Bands.below_stop
#check Unified.Local17.Bands.floorStop
#print axioms Unified.Local17.Bands.floorStop
#check Unified.Local17.Bands.floor_stop
#print axioms Unified.Local17.Bands.floor_stop
#check Unified.Local17.Bands.floor_le
#print axioms Unified.Local17.Bands.floor_le
#check Unified.Local17.Bands.floor_closed
#print axioms Unified.Local17.Bands.floor_closed
#check Unified.Local17.Bands.below_at
#print axioms Unified.Local17.Bands.below_at
#check Unified.Local17.Bands.floor_continuous
#print axioms Unified.Local17.Bands.floor_continuous
