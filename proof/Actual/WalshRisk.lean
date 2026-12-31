import Actual.WalshSum
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem Gaussian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}
variable [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {H G : ℝ≥0 → Ω → ℝ → ℝ} {T : ℝ≥0} {idx : Record} {A : Ω → ArrayR}

omit mΩ in
theorem stopped_clock (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (T : ℝ≥0) :
    (∫⁻ s : ℝ, ∫⁻ y : ℝ, ‖zeroExtendField
      (timeWindow 0 T (stopField (energyStop H 1) H)) (s,ω,y)^2‖ₑ) ≤ min 1 (pathEnergy H T ω) := by
  refine le_min ?_ ?_
  · refine le_trans ?_ (by simpa only [Nat.cast_one] using stopped_pathEnergy_le H 1 ω)
    exact lintegral_mono fun s => lintegral_mono fun y => by
      simp only [zeroExtendField,timeWindow]
      split_ifs <;> simp
  · rw [pathEnergy,← lintegral_indicator measurableSet_Ioc]
    apply lintegral_mono
    intro s
    by_cases ht : s ∈ Ioc (0:ℝ) T
    · rw [indicator_of_mem ht]
      apply lintegral_mono
      intro y
      simp only [zeroExtendField,timeWindow,stopField]
      split_ifs <;> simp
    · rw [indicator_of_notMem ht]
      have hs : s.toNNReal ∉ Ioc 0 T := fun h => ht ⟨Real.toNNReal_pos.mp h.1,
        Real.toNNReal_le_iff_le_coe.mp h.2⟩
      simp [zeroExtendField,timeWindow,hs]

omit mΩ in
theorem path_gap {f u : Ω → Plane → ℝ} (ω : Ω) (T : ℝ≥0)
    (hf : Measurable (f ω)) (hu : Measurable (u ω)) :
    pathEnergy (sample f - sample u) T ω = gap 2 T (f ω) (u ω)^2 := by
  have hm : Measurable (fun z => ‖f ω z - u ω z‖ₑ ^ (2:ℝ)) := (hf.sub hu).eNorm.pow_const _
  rw [gap_eq (by norm_num : (0:ℝ)<2) hf hu,← ENNReal.rpow_two,one_div,
    ENNReal.rpow_inv_rpow (by norm_num),Clock.spaceTime,lintegral_prod _ hm.aemeasurable,pathEnergy]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  apply lintegral_congr
  intro x
  simp only [sample,Pi.sub_apply,Real.coe_toNNReal _ hs.1.le,
    eNorm_pow,ENNReal.rpow_two]

def whiteModulus (ε : ℝ) (d : ℝ≥0∞) := d + (2 * (d^2+d)) / ENNReal.ofReal (ε^2)

theorem white_small {ε : ℝ} (he : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≤ 1 ∧ whiteModulus ε d ≤ η := by
  have hd : Tendsto id (𝓝[>] (0:ℝ≥0∞)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht0 := (ENNReal.continuous_rpow_const (y:=2)).continuousAt.tendsto.comp hd
  simp only [Function.comp_def,ENNReal.rpow_two,zero_pow (by decide : 2 ≠ 0)] at ht0
  have ht := ENNReal.Tendsto.const_mul (ht0.add hd) (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ∞))
  have h := hd.add (ENNReal.Tendsto.div_const ht (Or.inr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos he)).ne'))
  simp only [zero_add,mul_zero,ENNReal.zero_div] at h
  obtain ⟨d,hd',h1,h2⟩ := (Eventually.and (self_mem_nhdsWithin (a:=(0:ℝ≥0∞)) (s:=Ioi 0))
    ((hd.eventually (gt_mem_nhds zero_lt_one)).and (ENNReal.tendsto_nhds_zero.mp h η hη))).exists
  exact ⟨d,hd',le_of_lt h1,h2⟩

theorem white_risk [F.IsComplete P] [F.IsRightContinuous] {f u : Ω → Plane → ℝ}
    (W : WhiteNoise P F) (hf : ∀ ω, Measurable (f ω)) (hu : ∀ ω, Measurable (u ω))
    (hp : PredictableField F (sample f)) (hl : LocallySquareIntegrable P (sample f))
    {Y : Ω → ℝ} (hY : Evaluates W T (sample u) Y)
    {d : ℝ≥0∞} (hd : d ≤ 1) (h : P {ω | d ≤ gap 2 T (f ω) (u ω)} ≤ d)
    {ε : ℝ} (he : 0 < ε) :
    P {ω | ε < |Real.sqrt 2 * localIntegral W hp hl T ω - Y ω|} ≤ whiteModulus ε d := by
  classical
  obtain ⟨hq,hs,hy⟩ := hY
  let R := sample f - sample u
  have hr : PredictableField F R := Measurable.sub hp hq
  have ht := hr.isStoppingTime_energyStop 1
  let I := integralUpTo W (hr.stopField ht) (hr.memLp_energyStop 1) T
  let A := {ω | d ≤ gap 2 T (f ω) (u ω)}
  have ha (ω) (hω : ω ∉ A) : pathEnergy R T ω ≤ d^2 := by
    rw [path_gap ω T (hf ω) (hu ω)]
    exact pow_le_pow_left₀ zero_le (le_of_not_ge hω) _
  have hm : (∫⁻ ω, ENNReal.ofReal ((Real.sqrt 2 * I ω)^2) ∂P) ≤ 2*(d^2+d) := by
    rw [show I = _ from rfl,TailWalsh.normalized_isometry]
    apply mul_le_mul' le_rfl
    refine le_trans (lintegral_mono (fun ω => stopped_clock R ω T)) ?_
    have hb : (∫⁻ ω, d^2 + A.indicator (fun _ => 1) ω ∂P) ≤ d^2+d := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      exact add_le_add le_rfl ((lintegral_indicator_const_le A 1).trans (by rwa [one_mul]))
    apply le_trans _ hb
    apply lintegral_mono
    intro ω
    dsimp only
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      exact (min_le_left ..).trans (le_add_of_nonneg_left zero_le)
    · rw [indicator_of_notMem hω,add_zero]
      exact (min_le_right ..).trans (ha _ hω)
  have hv : Measurable (fun ω => ENNReal.ofReal ((Real.sqrt 2 * I ω)^2)) :=
    ((measurable_const.mul (Lp.stronglyMeasurable I).measurable).pow_const (2:ℕ)).ennreal_ofReal
  have hb := (meas_ge_le_lintegral_div hv.aemeasurable
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos he)).ne' ENNReal.ofReal_ne_top).trans
    (ENNReal.div_le_div_right hm _)
  refine (measure_mono_ae ?_).trans ((measure_union_le ..).trans (add_le_add h hb))
  filter_upwards [hy,stop_diff W hp hl hq hs ht hr (hr.memLp_energyStop 1) T] with ω hω hs'
  intro hε
  by_cases hx : ω ∈ A
  · exact Or.inl hx
  have ht' : (T : WithTop ℝ≥0) ≤ energyStop R 1 ω := by
    by_contra! hstop
    obtain ⟨s,hu',hs''⟩ := (energyStop_lt_iff 1 ω T).mp hstop
    rw [Nat.cast_one] at hs''
    exact hs''.not_ge ((pathEnergy_mono R ω hu'.le).trans ((ha ω hx).trans
      (by simpa using pow_le_pow_left₀ zero_le hd 2)))
  change ε < |Real.sqrt 2 * localIntegral W hp hl T ω - Y ω| at hε
  rw [← hω,← mul_sub,hs' ht'] at hε
  exact Or.inr (ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ he.le hε.le 2).trans_eq (sq_abs _)))
end SHEClosed.Actual.Limit
