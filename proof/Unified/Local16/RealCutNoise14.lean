import Unified.Local16.StrongSharedKernel
import Unified.TimeRestart
import Unified.MildWhiteShift
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Stable Unified.Local16.Strong Group17.StableArray
open G23.JointLaw (whiteRecord WhiteData MarkedData cell)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {E : Type*} [MeasurableSpace E] {V : Ω → E}

theorem white_future_full_indep (W : WhiteNoise P F) (r : ℝ≥0)
    (hv : Measurable[F r] V) : IndepFun V (futureWhite W r) P := by
  let A (i : Sheet .all) := (cell i).rectangle (r + startQ i.val) (r + stopQ i.val)
  have ha (i) (p) (hp : p ∈ (A i).carrier) : (r:ℝ) < p.1 :=
    lt_of_le_of_lt (NNReal.coe_le_coe.mpr (show r ≤ r+startQ i.val from le_self_add)) hp.1.1
  have hm (i : Sheet .all) : Measurable[SheTheorem.futureNoise W.value r] (W.value (A i)) :=
    Measurable.of_comap_le (le_iSup
      (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, (r:ℝ) < p.1} =>
        MeasurableSpace.comap (W.value B.val) inferInstance) ⟨A i,ha i⟩)
  have hf : Measurable[SheTheorem.futureNoise W.value r] (futureWhite W r) := by
    let _ := SheTheorem.futureNoise W.value r
    exact measurable_pi_iff.mpr fun i => (hm i).const_mul (Real.sqrt 2)
  exact indep_of_indep_of_le (W.future r) hv.comap_le hf.comap_le

theorem noise_eq {A B : NoiseSet} (he : A.carrier = B.carrier) : A = B := by
  cases A
  cases B
  cases he
  rfl

theorem white_rect_shift (r s t : ℝ≥0) (C : SpatialCell) :
    Shift.box r (C.rectangle s t) = C.rectangle (r+s) (r+t) := by
  apply noise_eq
  change Shift.move r (C.rectangle s t).carrier = _
  unfold Shift.move
  ext p
  constructor
  · rintro ⟨q,⟨hq,hpos⟩,rfl⟩
    change ((r:ℝ)+(s:ℝ) < (r:ℝ)+q.1 ∧ (r:ℝ)+q.1 ≤ (r:ℝ)+(t:ℝ)) ∧
      (0+q.2) ∈ C.carrier
    exact ⟨⟨add_lt_add_right hq.1.1 _,add_le_add_right hq.1.2 _⟩,by simpa using hq.2⟩
  · intro hp
    refine ⟨(p.1-r,p.2),⟨?_,?_⟩,?_⟩
    · change ((s:ℝ) < p.1-r ∧ p.1-r ≤ (t:ℝ)) ∧ p.2 ∈ C.carrier
      refine ⟨⟨?_,?_⟩,hp.2⟩
      · exact lt_sub_iff_add_lt.mpr (by simpa [add_comm] using hp.1.1)
      · exact sub_le_iff_le_add.mpr (by simpa [add_comm] using hp.1.2)
    · have : (r:ℝ) < p.1 := (NNReal.coe_le_coe.mpr (show r ≤ r+s from le_self_add)).trans_lt hp.1.1
      exact sub_pos.mpr this
    · ext <;> simp

theorem white_future_eq_shift (W : WhiteNoise P F) (r : ℝ≥0) :
    futureWhite W r = whiteRecord (Shift.white W r) := by
  funext ω i
  change Gaussian.driver W _ ω = Real.sqrt 2 * W.value (Shift.box r ((cell i).rectangle (startQ i.val) (stopQ i.val))) ω
  rw [white_rect_shift]
  rfl

/-- Full shifted marked record is independent of every arbitrary original
past random variable. It is a Borel function of counts of windows lying
strictly after the physical cut, not merely the driver's own past. -/
theorem marked_shift_full_indep (D : MarkedPRM a P F) (r : ℝ≥0)
    (hv : Measurable[F r] V) : IndepFun V (fullArray (Shift.prm D r) .all) P := by
  obtain ⟨g,hg,he⟩ := recover_fullArray (Shift.prm D r) .all
  have hm (i : Address .all) : Measurable[futureCounts D.count r]
      (D.count (Shift.window r (asWindow a i))) :=
    Measurable.of_comap_le (le_iSup
      (fun W : {W : Window a // ∀ p ∈ W.carrier, r < p.1} =>
        MeasurableSpace.comap (D.count W.val) inferInstance)
      ⟨Shift.window r (asWindow a i),Shift.window_after r (asWindow a i)⟩)
  have hC : Measurable[futureCounts D.count r] (countArray (Shift.prm D r) .all) := by
    let _ := futureCounts D.count r
    exact measurable_pi_iff.mpr fun i => (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hm i)
  have hi : IndepFun V (countArray (Shift.prm D r) .all) P :=
    indep_of_indep_of_le (D.future r) hv.comap_le hC.comap_le
  exact (hi.comp measurable_id hg).congr (.refl _ _) he.symm

theorem shift_mark_eq (r s t : ℝ≥0) (x y : ℝ) :
    Shift.shifted (fun _ : Ω => r) (fun z : Ω × Point => boxMark (r+s) (r+t) x y z.2) =
      fun z => boxMark s t x y z.2 := by
  funext z
  unfold Shift.shifted Shift.translate boxMark
  have he : (r+z.2.1,z.2.2) ∈ Ioc (r+s) (r+t) ×ˢ Ioc x y ×ˢ Ioi (0:ℝ) ↔
      z.2 ∈ Ioc s t ×ˢ Ioc x y ×ˢ Ioi (0:ℝ) := by
    simp only [mem_prod,mem_Ioc,mem_Ioi,add_lt_add_iff_left,add_le_add_iff_left]
  dsimp only
  by_cases h : z.2 ∈ Ioc s t ×ˢ Ioc x y ×ˢ Ioi (0:ℝ)
  · rw [indicator_of_mem (he.mpr h),indicator_of_mem h]
  · rw [indicator_of_notMem (fun h' => h (he.mp h')),indicator_of_notMem h]

theorem primitive_zero_cut (D : MarkedPRM a P F) (r s t : ℝ≥0) (x y : ℝ) (n : ℕ) (ω : Ω) :
    primitive a (D.N ω) (boxMark (r+s) (r+t) x y) n r = 0 := by
  have hz (p) (hp : p ∈ (exhaustion a n).carrier ∩ {q : Point | q.1 ≤ r}) :
      clipMark n (boxMark (r+s) (r+t) x y p) = 0 := by
    have hnot : p ∉ Ioc (r+s) (r+t) ×ˢ Ioc x y ×ˢ Ioi (0:ℝ) := by
      intro h
      exact (h.1.1.trans_le hp.2).not_ge (show r ≤ r+s from le_self_add)
    simp [boxMark,indicator_of_notMem hnot,clipMark]
  unfold primitive
  rw [setIntegral_congr_fun ((exhaustion a n).measurable.inter
    (measurableSet_le measurable_fst measurable_const)) hz,
    setIntegral_congr_fun ((exhaustion a n).measurable.inter
    (measurableSet_le measurable_fst measurable_const)) hz]
  simp

theorem box_zero_cut (D : MarkedPRM a P F) (r s t : ℝ≥0) (x y : ℝ)
    {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D (fun z => boxMark (r+s) (r+t) x y z.2) I) :
    ∀ᵐ ω ∂P, I r ω = 0 := by
  have hi' := hi.isIntegral
  obtain ⟨j,_,hu⟩ := ucp_subsequence (P:=P) (T:=r)
    (f:=fun n v ω => primitive a (D.N ω) (boxMark (r+s) (r+t) x y) n v) (g:=I) (hi' r)
  filter_upwards [hu] with ω hω
  have hh : ∀ᶠ k in atTop, |I r ω| ≤ (1/2:ℝ)^k := by
    filter_upwards [hω] with k hk
    simpa only [primitive_zero_cut,Real.dist_eq,zero_sub,abs_neg] using hk r le_rfl
  have h0 := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)) hh
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))

theorem box_record_shift (D : MarkedPRM a P F) (r s t : ℝ≥0) (x y : ℝ) :
    ∀ᵐ ω ∂P, boxValue (Shift.prm D r) s t x y ω =
      boxValue D (r+s) (r+t) x y ω := by
  let I := (exists_box D (r+s) (r+t) x y).choose
  have hI := (exists_box D (r+s) (r+t) x y).choose_spec
  have hJ := Shift.compensated_shift (isStoppingTime_const F r) hI (E:=Shift.prm D r) (fun _ => rfl)
  rw [shift_mark_eq] at hJ
  have hu := ((exists_box (Shift.prm D r) s t x y).choose_spec.unique hJ)
  filter_upwards [hu,box_zero_cut D r s t x y hI] with ω h hz
  change boxValue (Shift.prm D r) s t x y ω = I (r+t) ω
  unfold boxValue
  simpa only [I,sub_zero,hz] using h t

theorem window_eq {A B : Window a} (h : A.carrier = B.carrier) : A = B := by
  cases A
  cases B
  cases h
  rfl

theorem shifted_window_eq (a : Index) (r : ℝ≥0) (i : Address .all) :
    Shift.window r (asWindow a i) = shiftedWindow a r i := by
  apply window_eq
  change Shift.pushed r (rect i.1.1 i.1.2) = shiftedRect r i.1.1 i.1.2
  unfold Shift.pushed shiftedRect rect Shift.translate
  ext p
  constructor
  · rintro ⟨q,⟨hq,hq0⟩,rfl⟩
    change ((r:ℝ)+(i.1.1.1:ℝ) < (r:ℝ)+(q.1:ℝ) ∧
      (r:ℝ)+(q.1:ℝ) ≤ (r:ℝ)+(i.1.2.1:ℝ)) ∧ _ ∧ _
    exact ⟨⟨add_lt_add_right hq.1.1 _,add_le_add_right hq.1.2 _⟩,hq.2⟩
  · intro hp
    have hl : (0:ℝ) ≤ i.1.1.1 := by exact_mod_cast i.property.1
    have hpr : r < p.1 := NNReal.coe_lt_coe.mp
      ((le_add_of_nonneg_right hl).trans_lt hp.1.1)
    refine ⟨(p.1-r,p.2),⟨?_,tsub_pos_of_lt hpr⟩,?_⟩
    · change ((i.1.1.1:ℝ) < ((p.1-r:ℝ≥0):ℝ) ∧
        ((p.1-r:ℝ≥0):ℝ) ≤ (i.1.2.1:ℝ)) ∧ _ ∧ _
      rw [NNReal.coe_sub hpr.le]
      exact ⟨⟨lt_sub_iff_add_lt.mpr (by simpa [add_comm] using hp.1.1),
        sub_le_iff_le_add.mpr (by simpa [add_comm] using hp.1.2)⟩,hp.2⟩
    · ext <;> simp [add_tsub_cancel_of_le hpr.le]

theorem marked_future_eq_shift (D : MarkedPRM a P F) (r : ℝ≥0) :
    futureArray D r =ᵐ[P] fullArray (Shift.prm D r) .all := by
  have hb (i : Sheet .all) := box_record_shift D r (startQ i.val) (stopQ i.val)
    i.val.2.1 i.val.2.2
  filter_upwards [ae_all_iff.mpr hb] with ω hω
  apply Prod.ext
  · exact funext fun i => (hω i).symm
  · funext i
    change (D.count (shiftedWindow a r i) ω : ℝ) =
      (D.count (Shift.window r (asWindow a i)) ω : ℝ)
    rw [shifted_window_eq]

theorem marked_future_full_indep (D : MarkedPRM a P F) (r : ℝ≥0)
    (hv : Measurable[F r] V) : IndepFun V (futureArray D r) P :=
  (marked_shift_full_indep D r hv).congr (.refl _ _) (marked_future_eq_shift D r).symm

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.white_future_full_indep
#print axioms SHEG14.FirstHit.white_future_eq_shift
#print axioms SHEG14.FirstHit.marked_shift_full_indep
#print axioms SHEG14.FirstHit.box_record_shift

#print axioms SHEG14.FirstHit.marked_future_eq_shift
#print axioms SHEG14.FirstHit.marked_future_full_indep
