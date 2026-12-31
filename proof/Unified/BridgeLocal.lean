import Unified.BridgeMax

/-! Capping the predictable square integral at increasing levels yields
localization certificates. Atomless time removes the crossing endpoint even
on exceptional paths where the uncut energy is infinite. -/
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω × Point → ℝ}

namespace Localization

def energy (a : Index) (g : Ω × Point → ℝ) (ω : Ω) (t : ℝ≥0) :=
  ∫⁻ p in {p : Point | p.1 ≤ t}, ‖g (ω,p)‖ₑ ^ 2 ∂intensity a

omit m in
theorem energy_mono (a : Index) (g : Ω × Point → ℝ) (ω : Ω) : Monotone (energy a g ω) :=
  fun _ _ h => lintegral_mono_set (fun _ hp => le_trans hp h)

theorem energy_adapted (h : MarkedPredictable F g) (a : Index) (t : ℝ≥0) :
    Measurable[F t] (fun ω => energy a g ω t) := by
  let : MeasurableSpace Ω := F t
  let c (p : Ω × Point) : Iic t := ⟨min p.2.1 t, min_le_right p.2.1 t⟩
  have hc : Measurable c := (measurable_snd.fst.min measurable_const).subtype_mk
  have hm : Measurable (fun p : Ω × Point => g (p.1,min p.2.1 t,p.2.2)) := by
    have hu := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      (hc.prodMk measurable_fst)
    unfold MarkedPredictable at h
    have hcomp := Measurable.comp h (hu.prodMk measurable_snd.snd)
    exact hcomp
  have hs : MeasurableSet {p : Point | p.1 ≤ t} := measurableSet_le measurable_fst measurable_const
  convert (hm.eNorm.pow_const (2 : ℕ)).lintegral_prod_right'
    (ν := (intensity a).restrict {p | p.1 ≤ t}) using 1
  ext ω
  apply setLIntegral_congr_fun hs
  intro p hp
  simp [min_eq_left (show p.1 ≤ t from hp)]

def crossing (a : Index) (g : Ω × Point → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  sInf {t : ℝ≥0 | t = n ∨ (n : ℝ≥0∞) < energy a g ω t}

theorem crossing_stop [F.IsRightContinuous] (h : MarkedPredictable F g) (a : Index) (n : ℕ) :
    IsStoppingTime F (fun ω => (crossing a g n ω : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  simp only [WithTop.coe_lt_coe]
  have hx : {ω | crossing a g n ω < t} = {ω : Ω | (n : ℝ≥0) < t} ∪
      ⋃ i : ℕ, {ω | denseSeq ℝ≥0 i < t ∧ (n : ℝ≥0∞) < energy a g ω (denseSeq ℝ≥0 i)} := by
    ext ω
    simp only [mem_ofPred_eq,mem_union,mem_iUnion,crossing]
    rw [csInf_lt_iff (OrderBot.bddBelow _) ⟨(n : ℝ≥0),Or.inl rfl⟩]
    constructor
    · rintro ⟨s, (rfl|hs), hst⟩
      · exact Or.inl hst
      obtain ⟨_,⟨i,rfl⟩,hl,hu⟩ := (denseRange_denseSeq ℝ≥0).exists_between hst
      exact Or.inr ⟨i,hu,hs.trans_le (energy_mono a g ω hl.le)⟩
    · rintro (hn|⟨i,ht,hi⟩)
      · exact ⟨(n : ℝ≥0),Or.inl rfl,hn⟩
      exact ⟨_,Or.inr hi,ht⟩
  rw [hx]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun i => ?_)
  by_cases hi : denseSeq ℝ≥0 i < t
  · simp only [hi,true_and]
    exact F.mono hi.le _ (measurableSet_lt measurable_const (energy_adapted h a _))
  · simp [hi]

omit m in
theorem crossing_bound (a : Index) (g : Ω × Point → ℝ) (n : ℕ) (ω : Ω) :
    (∫⁻ p, ‖stopped (fun ξ => (crossing a g n ξ : WithTop ℝ≥0)) g (ω,p)‖ₑ ^ 2 ∂intensity a)
      ≤ (n : ℝ≥0∞) := by
  let t := crossing a g n ω
  let S := fun i : ℕ => {p : Point | p.1 ≤ denseSeq ℝ≥0 i ∧ denseSeq ℝ≥0 i < t}
  have hm (i) : MeasurableSet (S i) :=
    (measurableSet_le measurable_fst measurable_const).inter (MeasurableSet.const _)
  have hd : Directed (· ⊆ ·) S := by
    intro i j
    by_cases hi : denseSeq ℝ≥0 i < t
    · by_cases hj : denseSeq ℝ≥0 j < t
      · rcases le_total (denseSeq ℝ≥0 i) (denseSeq ℝ≥0 j) with h|h
        · exact ⟨j,fun _ hp => ⟨hp.1.trans h,hj⟩,Subset.rfl⟩
        exact ⟨i,Subset.rfl,fun _ hp => ⟨hp.1.trans h,hi⟩⟩
      exact ⟨i,Subset.rfl,fun _ hp => (hj hp.2).elim⟩
    exact ⟨j,fun _ hp => (hi hp.2).elim,Subset.rfl⟩
  let v := fun p => ‖g (ω,p)‖ₑ ^ 2
  refine le_trans (b := ∫⁻ p in ⋃ i, S i, v p ∂intensity a) ?_ ?_
  · rw [← lintegral_indicator (MeasurableSet.iUnion hm)]
    apply lintegral_mono_ae
    filter_upwards [no_fixed_time a t] with p hp
    by_cases he : (ω,p) ∈ untilSet (fun ξ => (crossing a g n ξ : WithTop ℝ≥0))
    · have ht : p.1 < t := lt_of_le_of_ne (WithTop.coe_le_coe.mp he.2) hp
      obtain ⟨_,⟨i,rfl⟩,hl,hu⟩ := (denseRange_denseSeq ℝ≥0).exists_between ht
      have hs : p ∈ ⋃ i, S i := mem_iUnion.mpr ⟨i,hl.le,hu⟩
      erw [stopped,indicator_of_mem he,indicator_of_mem hs]
    · erw [stopped,indicator_of_notMem he]
      simp
  rw [← withDensity_apply _ (MeasurableSet.iUnion hm),hd.measure_iUnion]
  apply iSup_le
  intro i
  by_cases hi : denseSeq ℝ≥0 i < t
  · rw [withDensity_apply _ (hm i)]
    refine le_trans (b := energy a g ω (denseSeq ℝ≥0 i))
      (lintegral_mono_set (fun _ hp => hp.1)) ?_
    exact le_of_not_gt fun h => hi.not_ge (csInf_le (OrderBot.bddBelow _) (Or.inr h))
  simp [S,hi]

theorem crossing_square [F.IsRightContinuous] (h : MarkedPredictable F g) (n : ℕ) :
    MemLp (stopped (fun ω => (crossing a g n ω : WithTop ℝ≥0)) g) 2 (P.prod (intensity a)) := by
  let f := stopped (fun ω => (crossing a g n ω : WithTop ℝ≥0)) g
  have hm : Measurable f := (h.stopped (crossing_stop h a n)).measurable
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ⟨(hm.pow_const (2 : ℕ)).aestronglyMeasurable, ?_⟩
  change (∫⁻ z, ‖f z ^ 2‖ₑ ∂P.prod (intensity a)) < ∞
  simp only [Real.eNorm_eq_ofReal_abs, abs_pow, ENNReal.ofReal_pow (abs_nonneg _)]
  simp only [← Real.eNorm_eq_ofReal_abs]
  rw [lintegral_prod _ (hm.eNorm.pow_const (2 : ℕ)).aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => (n : ℝ≥0∞)) (crossing_bound a g n)) ?_
  simp

theorem nonempty_of_finite_on_horizon [F.IsRightContinuous] (h : MarkedPredictable F g)
    (hf : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, (∫⁻ p in {q : Point | q.1 ≤ T},
      ‖g (ω,p)‖ₑ ^ 2 ∂intensity a) < ∞) : Nonempty (Localization a P F g) := by
  refine ⟨⟨fun n ω => (crossing a g n ω : WithTop ℝ≥0), crossing_stop h a,
    crossing_square h, ?_⟩⟩
  intro T
  filter_upwards [hf T] with ω hw
  obtain ⟨i, hi⟩ := ENNReal.exists_nat_gt hw.ne
  obtain ⟨j, hj⟩ := exists_nat_gt T
  let n := max i j
  have hn : T ≤ (n : ℝ≥0) := hj.le.trans (Nat.cast_le.mpr (le_max_right i j))
  have hs : energy a g ω T ≤ n := hi.le.trans (Nat.cast_le.mpr (le_max_left i j))
  refine ⟨n,WithTop.coe_le_coe.mpr ?_⟩
  apply le_csInf (show {t : ℝ≥0 | t = n ∨ (n : ℝ≥0∞) < energy a g ω t}.Nonempty
    from ⟨n,Or.inl rfl⟩)
  rintro t (rfl|ht)
  · exact hn
  exact le_of_not_gt fun hlt => ht.not_ge ((energy_mono a g ω hlt.le).trans hs)

theorem nonempty_iff [F.IsRightContinuous] (h : MarkedPredictable F g) :
    Nonempty (Localization a P F g) ↔ ∀ T : ℝ≥0, ∀ᵐ ω ∂P,
      (∫⁻ p in {q : Point | q.1 ≤ T}, ‖g (ω,p)‖ₑ ^ 2 ∂intensity a) < ∞ :=
  ⟨fun ⟨L⟩ => L.finite_on_horizon, nonempty_of_finite_on_horizon h⟩

end Localization
end Unified.Stable
#print axioms Unified.Stable.Localization.crossing_stop
#print axioms Unified.Stable.Localization.crossing_bound
#print axioms Unified.Stable.Localization.crossing_square
#print axioms Unified.Stable.Localization.nonempty_of_finite_on_horizon
#print axioms Unified.Stable.Localization.nonempty_iff
