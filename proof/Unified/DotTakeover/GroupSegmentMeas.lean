import Unified.DotTakeover.GroupSegmentUnion
import Unified.Local18.JumpBackward
import Unified.RegularEndpointMoment

/- The denominator is observed at the end of the segment. Measurability
   uses the original complete filtration under P. No completeness of
   the tilted measure Q on its own is assumed. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local17.Physical (FM focus moment focus_probe centered moment_meas)
variable {Ω : Type*} {Y : Paths.Process Ω} {k c p K C D s δ x : ℝ} {J i l : ℕ}

open scoped symmDiff
variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {A : ℝ≥0 → Ω → ℝ} {r b : ℝ≥0}

omit m in
theorem heat_cap (μ : FM) {u d : ℝ} (hd : 0 < d) (hu : d ≤ u) :
    HeatStart.evolve μ u 0 ≤ (μ.mass:ℝ) * heatKernel d 0 := by
  have h := hd.trans_le hu
  have hm : heatKernel u 0 ≤ heatKernel d 0 := by
    simp only [heatKernel,ite_eq_left h,ite_eq_left hd,zero_pow (by decide : 2 ≠ 0),neg_zero,
      zero_div,Real.exp_zero,mul_one]
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hu (by positivity)))
  refine (integral_mono (HeatStart.slice_integrable μ h 0) (integrable_const (heatKernel d 0))
    (fun z => (heatKernel_le_at_zero h (0-z)).trans hm)).trans_eq ?_
  rw [integral_const,smul_eq_mul,measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]

omit m in
theorem swing_bdd {w : Ω} (h : IsCadlag (fun t => Y t w)) (hb : b ≤ v J i) (r : ℝ≥0) :
    BddAbove ((fun t => |B Y k J i t w - B Y k J i r w|) '' Icc r b) := by
  have cm := h.continuous_comp (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω:=ℝ)))
  obtain ⟨M,hM⟩ := (isBounded_image_of_isCadlag_of_isCompact cm
    (isCompact_Icc (a:=r) (b:=b))).bddAbove
  refine ⟨scale i ^ (-k) * (M * heatKernel (32*scale i) 0) + B Y k J i r w,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have hs : 0 < 32 * scale i := mul_pos (by norm_num) (scale_pos i)
  have hu : 32*scale i ≤ 32*scale i + v J i - (t:ℝ) := by
    linarith [NNReal.coe_le_coe.mpr (ht.2.trans hb)]
  have hmass : ((Y t w).mass:ℝ) ≤ M := hM ⟨t,ht,rfl⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (B_nonneg ..),abs_of_nonneg (B_nonneg ..)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((heat_cap _ hs hu).trans (mul_le_mul_of_nonneg_right hmass (heatKernel_nonneg _ _)))
    (Real.rpow_nonneg (scale_pos _).le _)) le_rfl

omit m in
theorem swing_dense {w : Ω} (h : IsCadlag (fun t => Y t w)) (hr : r ≤ b)
    (hb : b ≤ v J i) {S : Set ℝ≥0} (hs : Dense S) (x : ℝ) :
    x < swing (fun t => B Y k J i t w) r b ↔
      ∃ t ∈ insert b (S ∩ Icc r b), x < |B Y k J i t w - B Y k J i r w| := by
  let f := fun t => |B Y k J i t w - B Y k J i r w|
  have ne : (f '' Icc r b).Nonempty := ⟨f b,b,right_mem_Icc.mpr hr,rfl⟩
  change x < sSup (f '' Icc r b) ↔ _
  rw [lt_csSup_iff (swing_bdd h hb r) ne]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hx⟩
    rcases ht.2.eq_or_lt with e | ht'
    · subst t
      exact ⟨b,mem_insert ..,hx⟩
    have bound : (t:ℝ) < 32*scale i + v J i := by
      linarith [scale_pos i,NNReal.coe_le_coe.mpr (ht.2.trans hb)]
    have hm : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
      (((Local18.Jumps.moving (Y:=fun u => Y u w) 0 bound nhdsWithin_le_nhds
        (h.isRightContinuous t).tendsto).const_mul (scale i ^ (-k))).sub_const
          (B Y k J i r w)).abs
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

theorem B_meas (ha : Adapted F Y) (hb : b ≤ v J i) {t : ℝ≥0} (ht : t ≤ b) :
    Measurable[F b] (B Y k J i t) := by
  have hpos : 0 < 32*scale i + v J i - (t:ℝ) := by
    linarith [scale_pos i,NNReal.coe_le_coe.mpr (ht.trans hb)]
  let : MeasurableSpace Ω := F b
  exact measurable_const.mul (Unified.Shift.Endpoint.measurable_evolve (Y:=Y t)
    ((ha t).mono (F.mono ht) le_rfl) hpos 0)

theorem swing_meas [F.IsComplete P] (ha : Adapted F Y)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w)) (hr : r ≤ b) (hb : b ≤ v J i) :
    Measurable[F b] (fun w => swing (fun t => B Y k J i t w) r b) := by
  obtain ⟨S,hs,hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let U := insert b (S ∩ Icc r b)
  have hu : U.Countable := (hs.mono inter_subset_left).insert b
  apply measurable_of_Ioi
  intro x
  let E := ⋃ t ∈ U, {w | x < |B Y k J i t w - B Y k J i r w|}
  have hm : MeasurableSet[F b] E := by
    let : MeasurableSpace Ω := F b
    refine MeasurableSet.biUnion hu (fun t ht => ?_)
    have ht' : t ≤ b := by
      rcases ht with h | h
      · exact le_of_eq h
      exact h.2.2
    have mt : Measurable (B Y k J i t) := B_meas (m:=m) ha hb ht'
    have mr : Measurable (B Y k J i r) := B_meas (m:=m) ha hb hr
    exact measurableSet_lt measurable_const (show Measurable
      (fun w => |B Y k J i t w - B Y k J i r w|) by fun_prop)
  let V := {w | x < swing (fun t => B Y k J i t w) r b}
  have he : V =ᵐ[P] E := by
    filter_upwards [hc] with w hw
    simpa only [V,E,U,mem_iUnion,mem_ofPred_eq,exists_prop] using
      (swing_dense (k:=k) hw hr hb hd x)
  have hn : MeasurableSet[F b] (E ∆ V) :=
    Filtration.IsComplete.measurableSet_of_null (measure_symmDiff_eq_zero_iff.mpr he.symm) b
  change MeasurableSet[F b] V
  rw [← symmDiff_symmDiff_cancel_left E V]
  exact hm.symmDiff hn

theorem factor_meas [F.IsComplete P] (ha : Adapted F Y)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w)) (had : Adapted F A) :
    Measurable[F (v J (l-1))] (factor Y A k c K J l) := by
  have hr : v J l ≤ v J (l-1) := v_anti (by omega)
  apply measurable_of_Ioi
  intro x
  by_cases hx : 1 ≤ x
  · have e : (factor Y A k c K J l) ⁻¹' Ioi x =
        ⋃ i ∈ Finset.Ico 1 l, {w | x < score Y A k c K J l i w} := by
      ext w
      simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_ofPred_eq,exists_prop,factor_lt_iff hx]
    rw [e]
    refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.Ico 1 l)) (fun i hi => ?_)
    have h : v J (l-1) ≤ v J i := v_anti (by
      have := (Finset.mem_Ico.mp hi).2
      omega)
    let : MeasurableSpace Ω := F (v J (l-1))
    have mn : Measurable (numerator Y k J l i) := swing_meas (m:=m) (P:=P) ha hc hr h
    have mb : Measurable (B Y k J i (v J l)) := B_meas (m:=m) ha h hr
    have md : Measurable (Δ A J l) := (had _).sub ((had _).mono (F.mono hr) le_rfl)
    exact measurableSet_lt measurable_const (show Measurable (score Y A k c K J l i) from
      mn.div (((measurable_const.add mb).mul measurable_const).mul
        ((measurable_const.add md).pow_const _)))
  have e : (factor Y A k c K J l) ⁻¹' Ioi x = univ :=
    Set.eq_univ_of_forall fun w => (lt_of_not_ge hx).trans_le (one_le w)
  rw [e]
  exact MeasurableSet.univ

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.factor_meas
