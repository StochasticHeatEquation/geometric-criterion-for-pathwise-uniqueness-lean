import Unified.Theory05.GridSampling

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

-- Dense-clock exit adapted from Theory13.NoiseExit (1505ddb80).
variable {Y : ℝ≥0 → Ω → ℝ}

def noiseExit (Y : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {s | ∃ j : ℕ, (denseSeq ℝ≥0 j : WithTop ℝ≥0) = s ∧
    (n:ℝ) < |Y (denseSeq ℝ≥0 j) ω|}

omit m in
theorem noise_lt (Y : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    noiseExit Y n ω < t ↔ ∃ j, denseSeq ℝ≥0 j < t ∧
      (n:ℝ) < |Y (denseSeq ℝ≥0 j) ω| := by
  rw [noiseExit,sInf_lt_iff]
  exact ⟨fun ⟨_,⟨j,rfl,hj⟩,ht⟩ => ⟨j,WithTop.coe_lt_coe.mp ht,hj⟩,
    fun ⟨j,ht,hj⟩ => ⟨_,⟨j,rfl,hj⟩,WithTop.coe_lt_coe.mpr ht⟩⟩

theorem noise_stop [F.IsRightContinuous] (h : ∀ s, Measurable[F s] (Y s)) (n : ℕ) :
    IsStoppingTime F (noiseExit Y n) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  simp only [noise_lt,ofPred_exists]
  refine MeasurableSet.iUnion fun j => ?_
  by_cases ht : denseSeq ℝ≥0 j < t
  · simp only [ht,true_and]
    apply F.mono ht.le
    let : MeasurableSpace Ω := F (denseSeq ℝ≥0 j)
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (h _))
  · simp [ht]

variable {Z : ℝ≥0 → Ω → ℝ}

omit m in
theorem noise_level {ω : Ω} (n : ℕ) (hz : Z 0 ω = 0) (hc : Continuous (fun s => Z s ω))
    (he : ∀ j, Z (denseSeq ℝ≥0 j) ω = Y (denseSeq ℝ≥0 j) ω)
    (ht : (t : WithTop ℝ≥0) ≤ noiseExit Y n ω) : |Z t ω| ≤ n := by
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with h|h
  · simp [← h,hz]
  have hh : Iio t ⊆ {s | |Z s ω| ≤ n} := by
    intro s hs
    change |Z s ω| ≤ n
    by_contra! hf
    have ho := isOpen_Iio (a := t) |>.inter
      (isOpen_lt (show Continuous (fun _ : ℝ≥0 => (n:ℝ)) from continuous_const) hc.abs)
    obtain ⟨j,hj,hj'⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open ho ⟨s,hs,hf⟩
    exact ht.not_gt ((noise_lt _ _ _ _).mpr ⟨j,hj,hj'.trans_eq (congrArg abs (he j))⟩)
  have hd := closure_minimal hh (isClosed_le hc.abs continuous_const)
  rw [closure_Iio' (a := t) ⟨0,h⟩] at hd
  exact hd self_mem_Iic

omit m in
theorem noise_covers {ω : Ω} (hc : Continuous (fun s => Z s ω))
    (he : ∀ j, Z (denseSeq ℝ≥0 j) ω = Y (denseSeq ℝ≥0 j) ω) (T : ℝ≥0) :
    ∀ᶠ n in atTop, (T : WithTop ℝ≥0) ≤ noiseExit Y n ω := by
  obtain ⟨r,hr⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).bddAbove_image hc.abs.continuousOn
  obtain ⟨j,hj⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop j] with n hn
  by_contra! hf
  obtain ⟨k,hk,hs⟩ := (noise_lt Y n ω T).mp hf
  rw [← he] at hs
  exact (not_lt_of_ge ((hr (mem_image_of_mem _ (show denseSeq ℝ≥0 k ∈ Icc (0:ℝ≥0) T from
    ⟨bot_le,hk.le⟩))).trans (hj.le.trans (Nat.cast_le.mpr hn)))) hs

theorem exit_seq [F.IsRightContinuous] (ha : Adapted F X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    IsLocalizingSequence F (noiseExit X) P where
  isStoppingTime := noise_stop ha
  mono := by
    apply ae_of_all
    intro ω i j hij
    apply sInf_le_sInf
    rintro _ ⟨k,rfl,hk⟩
    exact ⟨k,rfl,(Nat.cast_le.mpr hij).trans_lt hk⟩
  tendsto_top := by
    filter_upwards [hc] with ω hw
    refine tendsto_order.mpr ⟨?_,fun a ha => (not_top_lt ha).elim⟩
    intro a h
    obtain ⟨u,rfl⟩ := WithTop.ne_top_iff_exists.mp h.ne
    filter_upwards [noise_covers (Y := X) hw (fun _ => rfl) (u+1)] with n hn
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_add_one u)) hn

omit m in
theorem path_stop {ω : Ω} (hc : Continuous (fun u => X u ω)) (τ : Ω → WithTop ℝ≥0) :
    Continuous (fun u => stoppedProcess X τ u ω) := by
  apply hc.comp
  apply continuous_iff_continuousAt.mpr
  intro u
  have hn : min (u : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top u)).ne
  exact (WithTop.tendsto_untopA hn).comp
    (WithTop.continuous_coe.continuousAt.tendsto.min tendsto_const_nhds)

omit m in
theorem under_exit {ω : Ω} (hz : X 0 = 0) (hc : Continuous (fun u => X u ω))
    {n : ℕ} (ht : τ ≤ noiseExit X n) (t : ℝ≥0) :
    |stoppedProcess X τ t ω| ≤ n := by
  have hn : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
  apply noise_level (Y := X) n (congrFun hz ω) hc (fun _ => rfl)
  rw [WithTop.untopA_eq_untop hn,WithTop.coe_untop]
  exact (min_le_right ..).trans (ht ω)

#print axioms exit_seq
end Theory05.Walsh.Grid
