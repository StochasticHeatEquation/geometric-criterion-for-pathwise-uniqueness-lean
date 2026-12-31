import Unified.DotTakeover.GroupSegmentGlue

/- A deterministic physical window with arbitrary scale and horizon.
   End-time measurability proved in the original completed filtration.
   The upper endpoint is included even if the process jumps there. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local17.Physical (FM focus moment focus_probe centered moment_meas)
variable {Ω : Type*} {Y : Paths.Process Ω} {k c p K C D s δ x : ℝ} {J i l : ℕ}

open scoped symmDiff
variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {A : ℝ≥0 → Ω → ℝ} {r b : ℝ≥0}


variable {H : ℝ}

def read (Y : Paths.Process Ω) (k s H : ℝ) (t : ℝ≥0) (w : Ω) :=
  s^(-k) * HeatStart.evolve (Y t w) (H-t) 0

omit m in
theorem read_nonneg (hs : 0 < s) (Y : Paths.Process Ω) (k H : ℝ) (t : ℝ≥0) (w : Ω) :
    0 ≤ read Y k s H t w :=
  mul_nonneg (Real.rpow_nonneg hs.le _) (HeatStart.nonneg _ _ _)

omit m in
theorem read_bdd (hscale : 0 < s) {w : Ω} (h : IsCadlag (fun t => Y t w)) (hb : (b:ℝ) < H) (r : ℝ≥0) :
    BddAbove ((fun t => |read Y k s H t w - read Y k s H r w|) '' Icc r b) := by
  have cm := h.continuous_comp (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω:=ℝ)))
  obtain ⟨M,hM⟩ := (isBounded_image_of_isCadlag_of_isCompact cm
    (isCompact_Icc (a:=r) (b:=b))).bddAbove
  refine ⟨s ^ (-k) * (M * heatKernel (H-b) 0) + read Y k s H r w,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have hs : 0 < H - (b:ℝ) := sub_pos.mpr hb
  have hu : H-b ≤ H-(t:ℝ) := sub_le_sub_left (NNReal.coe_le_coe.mpr ht.2) H
  have hmass : ((Y t w).mass:ℝ) ≤ M := hM ⟨t,ht,rfl⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (read_nonneg hscale _ _ _ _ _),abs_of_nonneg (read_nonneg hscale _ _ _ _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((heat_cap _ hs hu).trans (mul_le_mul_of_nonneg_right hmass (heatKernel_nonneg _ _)))
    (Real.rpow_nonneg hscale.le _)) le_rfl

omit m in
theorem read_dense (hscale : 0 < s) {w : Ω} (h : IsCadlag (fun t => Y t w)) (hr : r ≤ b)
    (hb : (b:ℝ) < H) {S : Set ℝ≥0} (hs : Dense S) (x : ℝ) :
    x < swing (fun t => read Y k s H t w) r b ↔
      ∃ t ∈ insert b (S ∩ Icc r b), x < |read Y k s H t w - read Y k s H r w| := by
  let f := fun t => |read Y k s H t w - read Y k s H r w|
  have ne : (f '' Icc r b).Nonempty := ⟨f b,b,right_mem_Icc.mpr hr,rfl⟩
  change x < sSup (f '' Icc r b) ↔ _
  rw [lt_csSup_iff (read_bdd hscale h hb r) ne]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hx⟩
    rcases ht.2.eq_or_lt with e | ht'
    · subst t
      exact ⟨b,mem_insert ..,hx⟩
    have bound : (t:ℝ) < H := (NNReal.coe_le_coe.mpr ht.2).trans_lt hb
    have hm : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
      (((Local18.Jumps.moving (Y:=fun u => Y u w) 0 bound nhdsWithin_le_nhds
        (h.isRightContinuous t).tendsto).const_mul (s ^ (-k))).sub_const
          (read Y k s H r w)).abs
    obtain ⟨d,hd,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hm.eventually (lt_mem_nhds hx))
    obtain ⟨z,hz,htz,hzd⟩ := hs.exists_between (lt_min hd ht')
    exact ⟨z,Or.inr ⟨hz,ht.1.trans htz.le,(lt_min_iff.mp hzd).2.le⟩,
      he ⟨htz,(lt_min_iff.mp hzd).1⟩⟩
  rintro ⟨t,ht,hx⟩
  have ht' : t ∈ Icc r b := by
    rcases ht with e | ht
    · subst t
      exact right_mem_Icc.mpr hr
    exact ht.2
  exact ⟨f t,⟨t,ht',rfl⟩,hx⟩

theorem read_meas (ha : Adapted F Y) (hb : (b:ℝ) < H) {t : ℝ≥0} (ht : t ≤ b) :
    Measurable[F b] (read Y k s H t) := by
  have hpos : 0 < H - (t:ℝ) := sub_pos.mpr ((NNReal.coe_le_coe.mpr ht).trans_lt hb)
  let : MeasurableSpace Ω := F b
  exact measurable_const.mul (Unified.Shift.Endpoint.measurable_evolve (Y:=Y t)
    ((ha t).mono (F.mono ht) le_rfl) hpos 0)

theorem read_swing_meas [F.IsComplete P] (hscale : 0 < s) (ha : Adapted F Y)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w)) (hr : r ≤ b) (hb : (b:ℝ) < H) :
    Measurable[F b] (fun w => swing (fun t => read Y k s H t w) r b) := by
  obtain ⟨S,hs,hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let U := insert b (S ∩ Icc r b)
  have hu : U.Countable := (hs.mono inter_subset_left).insert b
  apply measurable_of_Ioi
  intro x
  let E := ⋃ t ∈ U, {w | x < |read Y k s H t w - read Y k s H r w|}
  have hm : MeasurableSet[F b] E := by
    let : MeasurableSpace Ω := F b
    refine MeasurableSet.biUnion hu (fun t ht => ?_)
    have ht' : t ≤ b := by
      rcases ht with h | h
      · exact le_of_eq h
      exact h.2.2
    have mt : Measurable (read Y k s H t) := read_meas (m:=m) ha hb ht'
    have mr : Measurable (read Y k s H r) := read_meas (m:=m) ha hb hr
    exact measurableSet_lt measurable_const (show Measurable
      (fun w => |read Y k s H t w - read Y k s H r w|) by fun_prop)
  let V := {w | x < swing (fun t => read Y k s H t w) r b}
  have he : V =ᵐ[P] E := by
    filter_upwards [hc] with w hw
    simpa only [V,E,U,mem_iUnion,mem_ofPred_eq,exists_prop] using
      (read_dense (k:=k) hscale hw hr hb hd x)
  have hn : MeasurableSet[F b] (E ∆ V) :=
    Filtration.IsComplete.measurableSet_of_null (measure_symmDiff_eq_zero_iff.mpr he.symm) b
  change MeasurableSet[F b] V
  rw [← symmDiff_symmDiff_cancel_left E V]
  exact hm.symmDiff hn

omit m in
theorem zoom_physical (hs : 0 < s) (hD : δ < D) {q : ℝ} (hq : q ∈ Icc (0:ℝ) δ)
    (w : Ω) : zoomB Y k r s D q w = read Y k s (r+s*D) (along r s q) w := by
  rw [zoomB,focus_probe hs (sub_pos.mpr (hq.2.trans_lt hD)),read,centered,
    along_coe hs.le hq.1,show s*(D-q) = (r:ℝ)+s*D-(r+s*q) by ring]

omit m in
theorem zoom_swing (hs : 0 < s) (hd : 0 < δ) (hD : δ < D) (w : Ω) :
    swing (fun q => zoomB Y k r s D q w) 0 δ =
    swing (fun t => read Y k s (r+s*D) t w) r (along r s δ) := by
  unfold swing
  rw [← along_image hs hd,image_image]
  congr 1
  apply Set.image_congr
  intro q hq
  dsimp only
  rw [zoom_physical hs hD hq,zoom_physical hs hD (left_mem_Icc.mpr hd.le),along_zero]

def zoomEvent (Y : Paths.Process Ω) (A : ℝ≥0 → Ω → ℝ)
    (k c K : ℝ) (r : ℝ≥0) (s δ D x : ℝ) : Set Ω :=
  {w | x*δ^c*(1+(A (along r s δ) w-A r w))^K <
    swing (fun q => zoomB Y k r s D q w) 0 δ / (1+zoomB Y k r s D 0 w)}

theorem zoomEvent_meas [F.IsComplete P] (ha : Adapted F Y)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w)) (had : Adapted F A)
    (hs : 0 < s) (hd : 0 < δ) (hD : δ < D) (x : ℝ) :
    MeasurableSet[F (along r s δ)] (zoomEvent Y A k c K r s δ D x) := by
  have hr : r ≤ along r s δ := NNReal.coe_le_coe.mp (by
    rw [along_coe hs.le hd.le]
    exact le_add_of_nonneg_right (mul_nonneg hs.le hd.le))
  have hb : (along r s δ : ℝ) < r+s*D := by
    rw [along_coe hs.le hd.le]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hD hs) _
  have mu := read_swing_meas (k:=k) hs ha hc hr hb
  have mv := read_meas (k:=k) (s:=s) ha hb hr
  unfold zoomEvent
  simp only [zoom_swing hs hd hD,zoom_physical hs hD (left_mem_Icc.mpr hd.le),along_zero]
  let : MeasurableSpace Ω := F (along r s δ)
  have md : Measurable (fun w => A (along r s δ) w-A r w) :=
    (had _).sub ((had _).mono (F.mono hr) le_rfl)
  have ml : Measurable (fun w => x*δ^c*(1+(A (along r s δ) w-A r w))^K) :=
    measurable_const.mul (((measurable_const (a:=(1:ℝ))).add md).pow_const K)
  exact measurableSet_lt ml (mu.div ((measurable_const (a:=(1:ℝ))).add mv))

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.zoomEvent_meas
