import SheTheorem.LocalIntegral

/-!
An integrable majorant for the clock of a continuous local Walsh integral
on paths staying in a fixed band. Stop at first exit and at the energy
levels used by the native construction, then pass to the limit by Fatou.
-/

noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace Unified.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ} {B : ℝ}

/-- First entrance into the open complement of the closed band, infinite if empty. -/
def bandExit (X : ℝ≥0 → Ω → ℝ) (B : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {u | ∃ s : ℝ≥0, (s : WithTop ℝ≥0) = u ∧ B < |X s ω|}

omit m in
theorem bandExit_lt (ω : Ω) (t : ℝ≥0) :
    bandExit X B ω < t ↔ ∃ s : ℝ≥0, s < t ∧ B < |X s ω| := by
  rw [bandExit, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨s, rfl, hs⟩, hst⟩ ↦ ⟨s, WithTop.coe_lt_coe.mp hst, hs⟩,
    fun ⟨s, hst, hs⟩ ↦ ⟨s, ⟨s, rfl, hs⟩, WithTop.coe_lt_coe.mpr hst⟩⟩

theorem bandExit_stopping [F.IsRightContinuous] (ha : StronglyAdapted F X)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (B : ℝ) : IsStoppingTime F (bandExit X B) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let q := denseSeq ℝ≥0
  have hd : Dense (range q) := denseRange_denseSeq _
  have he : {ω | bandExit X B ω < t} =
      ⋃ i : ℕ, ⋃ (_ : q i < t), {ω | B < |X (q i) ω|} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, bandExit_lt]
    constructor
    · rintro ⟨s, hst, hs⟩
      have ho : IsOpen (Iio t ∩ {u | B < |X u ω|}) :=
        isOpen_Iio.inter (isOpen_lt continuous_const (hc ω).abs)
      obtain ⟨_, ⟨i, rfl⟩, hi, hj⟩ := hd.exists_mem_open ho ⟨s, hst, hs⟩
      exact ⟨i, hi, hj⟩
    · rintro ⟨i, hi, hj⟩
      exact ⟨q i, hi, hj⟩
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun hi ↦
    F.mono hi.le _ (measurableSet_lt measurable_const (continuous_abs.measurable.comp (ha (q i)).measurable))

omit m in
theorem bandExit_bound (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (hz : X 0 = 0)
    (hB : 0 < B) (ω : Ω) (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ bandExit X B ω) :
    |X t ω| ≤ B := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have h0 : |X 0 ω| ≤ a := by simpa [hz] using (hB.trans ha).le
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ t from bot_le)
    (hc ω).abs.continuousOn (show a ∈ Icc |X 0 ω| |X t ω| from ⟨h0, ha'.le⟩)
  have hst : s < t := hs.2.lt_of_ne fun hst ↦ by subst s; exact ha'.ne he.symm
  exact ht.not_gt ((bandExit_lt ω t).mpr ⟨s, hst, ha.trans_eq he.symm⟩)

omit m in
theorem stopped_band_bound (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (hz : X 0 = 0)
    (hB : 0 < B) (σ : Ω → WithTop ℝ≥0) (ω : Ω) (T : ℝ≥0) :
    |stoppedProcess (stoppedProcess X σ) (bandExit X B) T ω| ≤ B := by
  rw [stoppedProcess_stoppedProcess]
  let u := min (T : WithTop ℝ≥0) ((bandExit X B ⊓ σ) ω)
  have hu : u ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top T)).ne
  apply bandExit_bound hc hz hB ω u.untopA
  rw [WithTop.untopA_eq_untop hu, WithTop.coe_untop]
  exact (min_le_right ..).trans (inf_le_left (a := bandExit X B) (b := σ) ω)

omit m in
theorem energy_stop_agree {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {ω : Ω}
    (ht : (T : WithTop ℝ≥0) ≤ τ ω) :
    pathEnergy (stopField τ H) T ω = pathEnergy H T ω := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hpos := Real.toNNReal_pos.mpr hs.1
  have hle := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans ht
  simp only [spatialEnergy, stopField, ite_eq_left (And.intro hpos hle)]

variable [IsProbabilityMeasure P]

theorem clock_second_moment_le (W : WhiteNoise P F) (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) (T : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, |integralUpTo W h hf T ω| ≤ B) :
    (∫⁻ ω, pathEnergy H T ω ∂P) ≤ ENNReal.ofReal (B^2) := by
  have hm := integralUpTo_sub_secondMoment W h hf (show (0 : ℝ≥0) ≤ T from bot_le)
  rw [integralUpTo_zero, sub_zero] at hm
  have hu : (∫ ω, (integralUpTo W h hf T ω)^2 ∂P) ≤ B^2 := by
    refine (integral_mono_ae (Lp.memLp (integralUpTo W h hf T)).integrable_sq
      (integrable_const (B^2)) ?_).trans_eq (by simp)
    filter_upwards [hb] with ω hω using sq_le_sq.mpr (hω.trans (le_abs_self _))
  rw [hm] at hu
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hu)
  rw [ofReal_integral_eq_lintegral_ofReal (timeWindow_memLp hf 0 T).integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp_rw [← Real.eNorm_of_nonneg (sq_nonneg _)]
  rw [(h.timeWindow 0 T).totalEnergy_eq]
  refine lintegral_mono fun ω ↦ le_trans ?_ (setLIntegral_le_lintegral (Ioc (0 : ℝ) (T : ℝ)) _)
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hst : s.toNNReal ∈ Ioc (0 : ℝ≥0) T :=
    ⟨Real.toNNReal_pos.mpr hs.1, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  simp only [spatialEnergy, zeroExtendField, ite_eq_left hs.1.le, timeWindow, ite_eq_left hst]

variable [F.IsRightContinuous] [F.IsComplete P]

theorem localized_clock_bound (W : WhiteNoise P F) (h : PredictableField F H)
    (hL : LocallySquareIntegrable P H) (hB : 0 < B) (T : ℝ≥0) (n : ℕ) :
    (∫⁻ ω, pathEnergy (stopField (bandExit (localIntegral W h hL) B)
      (stopField (energyStop H n) H)) T ω ∂P) ≤ ENNReal.ofReal (B^2) := by
  have hs := localIntegral_spec W h hL
  have hc := hs.1.1
  have hτ := bandExit_stopping hs.2.2.1 hc B
  have hn := h.isStoppingTime_energyStop n
  have hf := h.memLp_energyStop (P := P) n
  have he := integralUpTo_stopped_ae W (h.stopField hn) hf hτ (hs.1.2 n)
    (continuous_stopped_path _ hc) T
  refine clock_second_moment_le W ((h.stopField hn).stopField hτ)
    (stopField_memLp hτ hf) T ?_
  filter_upwards [he] with ω hω
  rw [hω]
  exact stopped_band_bound hc hs.2.1 hB _ ω T

omit m in
theorem energy_nested_agree {τ σ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {ω : Ω}
    (ht : (T : WithTop ℝ≥0) ≤ σ ω) :
    pathEnergy (stopField τ (stopField σ H)) T ω = pathEnergy (stopField τ H) T ω := by
  have he : stopField τ (stopField σ H) = stopField σ (stopField τ H) := by
    funext t w x
    unfold stopField
    split_ifs <;> rfl
  rw [he]
  exact energy_stop_agree ht

/-- The majorant is the clock stopped at the first exit from the closed band.
It agrees with the original clock on every path staying strictly inside. -/
theorem walsh_clock (W : WhiteNoise P F) (h : PredictableField F H)
    (hL : LocallySquareIntegrable P H) (hB : 0 < B) (T : ℝ≥0) :
    ∃ A : Ω → ℝ≥0∞, AEMeasurable A P ∧ (∫⁻ ω, A ω ∂P) ≤ ENNReal.ofReal (B^2) ∧
      ∀ᵐ ω ∂P, (∀ t ≤ T, |localIntegral W h hL t ω| < B) → pathEnergy H T ω ≤ A ω := by
  let τ := bandExit (localIntegral W h hL) B
  have hs := localIntegral_spec W h hL
  have hτ : IsStoppingTime F τ := bandExit_stopping hs.2.2.1 hs.1.1 B
  let A := pathEnergy (stopField τ H) T
  have ha : Measurable A := ((h.stopField hτ).measurable_pathEnergy T).mono (F.le T) le_rfl
  refine ⟨A, ha.aemeasurable, ?_, ?_⟩
  · let E := fun n ↦ pathEnergy (stopField τ (stopField (energyStop H n) H)) T
    have hm (n : ℕ) : Measurable (E n) :=
      (((h.stopField (h.isStoppingTime_energyStop n)).stopField hτ).measurable_pathEnergy T).mono
        (F.le T) le_rfl
    have he : ∀ᵐ ω ∂P, A ω = liminf (fun n ↦ E n ω) atTop := by
      filter_upwards [(hL.isLocalizingSequence h).tendsto_top] with ω hω
      apply Eq.symm
      apply Tendsto.liminf_eq
      apply tendsto_const_nhds.congr'
      filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top T))] with n hn
      exact (energy_nested_agree hn.le).symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le ?_)
    exact (Eventually.of_forall (localized_clock_bound W h hL hB T)).frequently
  · refine ae_of_all _ fun ω hb ↦ ?_
    have ht : (T : WithTop ℝ≥0) ≤ τ ω := by
      rw [← not_lt, bandExit_lt]
      rintro ⟨s, hs, he⟩
      exact (hb s hs.le).not_ge he.le
    exact (energy_stop_agree ht).symm.le

end Unified.Gaussian
