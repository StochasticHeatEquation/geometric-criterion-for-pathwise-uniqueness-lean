import Unified.Theory09.Dyadic

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

def readAt (X : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (f : ℝ → ℝ) (r : ℝ) (ω : Ω) :=
  Gaussian.pair (X (endTime σ r.toNNReal ω) ω) f

def driftAt (X : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (f : ℝ → ℝ) (r : ℝ) (ω : Ω) :=
  (1/2:ℝ) * ∫ s in Ioc (0:ℝ) (endTime σ r.toNNReal ω : ℝ), Gaussian.drift X f ω s

theorem pair_cont (hf : Gaussian.IsTest f) :
    Continuous (fun ν => Gaussian.pair ν f) := by
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  exact FiniteMeasure.continuous_integral
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf.1.continuous B hB)

theorem pair_meas (hf : Gaussian.IsTest f) :
    Measurable (fun ν => Gaussian.pair ν f) := by
  have hm : Measurable (fun ν : FiniteMeasure ℝ => (ν:Measure ℝ)) := measurable_subtypeVal
  have h₁ := (Measure.measurable_lintegral hf.1.continuous.measurable.ennreal_ofReal).comp hm
  have h₂ := (Measure.measurable_lintegral hf.1.continuous.measurable.neg.ennreal_ofReal).comp hm
  convert h₁.ennreal_toReal.sub h₂.ennreal_toReal using 1
  funext ν
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (hf.1.continuous.integrable_of_hasCompactSupport hf.2)

theorem second_test (hf : Gaussian.IsTest f) : Gaussian.IsTest (deriv (deriv f)) :=
  ⟨(contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2,hf.2.deriv.deriv⟩

omit m in
theorem endTime_min {t : ℝ≥0} (ht : ∀ ω, σ ω ≤ t) (ω : Ω) (r : ℝ) :
    endTime σ r.toNNReal ω = min r.toNNReal (endTime σ t ω) := by
  conv_lhs => unfold endTime; rw [← endTime_eq ht ω,← WithTop.coe_min]
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
  rfl

omit m in
theorem driftAt_eq {t : ℝ≥0} (ht : ∀ ω, σ ω ≤ t) (ω : Ω) {r : ℝ} (hr : 0 ≤ r) :
    driftAt X σ f r ω = primitive (endTime σ t ω : ℝ)
      (fun s => (1/2:ℝ) * Gaussian.drift X f ω s) r := by
  rw [driftAt,endTime_min ht,NNReal.coe_min,Real.coe_toNNReal _ hr,primitive,integral_const_mul]

omit m in
theorem split_read (μ : FiniteMeasure ℝ) (r : ℝ) (ω : Ω) :
    readAt X σ f r ω = Gaussian.pair μ f + driftAt X σ f r ω +
      stoppedProcess (residual μ X f) σ r.toNNReal ω := by
  unfold readAt driftAt endTime stoppedProcess residual
  ring

variable [F.IsRightContinuous] [F.IsComplete P]

omit [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem read_adapted (H : Paths.PathData P F 2 μ X u) (hσ : IsStoppingTime F σ)
    (hf : Gaussian.IsTest f) (r : ℝ) : StronglyMeasurable[F r.toNNReal] (readAt X σ f r) := by
  classical
  let E := {ω | Continuous (fun s => X s ω)}
  have hE : ∀ᵐ ω ∂P, ω ∈ E := H.gaussian rfl
  let Z := fun s => E.indicator (fun ω => Gaussian.pair (X s ω) f)
  have had : StronglyAdapted F Z := by
    intro s
    have hm : MeasurableSet[F s] E := by
      apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) MeasurableSet.univ
      filter_upwards [hE] with ω hω using iff_of_true hω trivial
    exact (((pair_meas hf).comp (H.adapted s)).indicator hm).stronglyMeasurable
  have hc (ω) : Continuous (fun s => Z s ω) := by
    by_cases hω : ω ∈ E
    · simp only [Z,indicator_of_mem hω]
      exact (pair_cont hf).comp hω
    · simp only [Z,indicator_of_notMem hω]
      exact continuous_const
  apply Measurable.stronglyMeasurable
  intro B hB
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    ((had.stoppedProcess hc hσ r.toNNReal).measurable hB)
  filter_upwards [hE] with ω hω
  simp only [mem_preimage,readAt,stoppedProcess,Z,indicator_of_mem hω,endTime]

theorem fixed_martingale (S : Gaussian.Solution W γ μ X u) (hσ : IsStoppingTime F σ)
    {n : ℕ} (hle : σ ≤ energyStop (rootRate u (2*γ)) n) (hf : Gaussian.IsTest f) :
    Martingale (stoppedProcess (residual μ X f) σ) F P ∧
    ∀ s, MemLp (stoppedProcess (residual μ X f) σ s) 2 P := by
  let hp := (test_pred S.paths.predictable γ hf).stopField hσ
  let hi := test_mem (P := P) S.paths.predictable hσ hle hf
  have hm := (integralProcess_martingale W hp hi).smul (Real.sqrt 2)
  have he (s) : stoppedProcess (residual μ X f) σ s =ᵐ[P]
      (Real.sqrt 2 • integralProcess W hp hi) s := by
    refine (test_residual S hσ hle hf s).trans ?_
    filter_upwards [integralProcess_ae W hp hi s] with ω hω
    exact congrArg (fun v : ℝ => Real.sqrt 2 * v) hω
  constructor
  · apply hm.congr _ (fun s => (he s).symm)
    intro s
    apply Measurable.stronglyMeasurable
    intro B hB
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((hm.1 s).measurable hB)
    filter_upwards [he s] with ω hω
    simp only [mem_preimage,hω]
  · intro s
    exact MemLp.ae_eq (test_residual S hσ hle hf s).symm
      ((Lp.memLp (integralUpTo W hp hi s)).const_mul (Real.sqrt 2))

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem read_paths (H : Paths.PathData P F 2 μ X u) (a j : ℝ) (n : ℕ) (T t : ℝ≥0)
    (hf : Gaussian.IsTest f) :
    let σ := shapeStop X u a j n T t
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P,
      Continuous (fun r => readAt X σ f r ω) ∧ ∀ r, |readAt X σ f r ω| ≤ C := by
  intro σ
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hb := (norm_nonneg _).trans (hB 0)
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  refine ⟨B*(μ.mass+n:ℝ),by positivity,?_⟩
  filter_upwards [H.gaussian rfl,H.cadlag,H.initial] with ω hc hd hi
  constructor
  · simp only [readAt,endTime_min ht]
    exact (pair_cont hf).comp (hc.comp (continuous_real_toNNReal.min continuous_const))
  intro r
  rw [← Real.norm_eq_abs]
  refine (Clock.pairing_bound hB (X (endTime σ r.toNNReal ω) ω)).trans
    (mul_le_mul_of_nonneg_left ?_ hb)
  rw [endTime_min ht]
  let s := min r.toNNReal (endTime σ t ω)
  change ((X s ω).mass:ℝ) ≤ _
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hs|hs
  · rw [← hs,hi]
    exact le_add_of_nonneg_right (by positivity)
  have hle : (s : WithTop ℝ≥0) ≤ σ ω := by
    rw [← endTime_eq ht]
    exact WithTop.coe_le_coe.mpr (min_le_right ..)
  simp only [σ,shapeStop,le_min_iff,WithTop.coe_le_coe] at hle
  have he := Clock.left_mass_le hd hs hle.2.1
  rw [(hc.continuousAt.continuousWithinAt (s := Iic s)).leftLim_eq] at he
  exact he.trans (le_add_of_nonneg_left (by positivity))

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem drift_paths (H : Paths.PathData P F 2 μ X u) (a j : ℝ) (n : ℕ) (T t : ℝ≥0)
    (hf : Gaussian.IsTest f) :
    let σ := shapeStop X u a j n T t
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P,
      Continuous (fun s => (1/2:ℝ)*Gaussian.drift X f ω s) ∧
      (∀ s ∈ Ioc (0:ℝ) (endTime σ t ω : ℝ), |(1/2:ℝ)*Gaussian.drift X f ω s| ≤ C) ∧
      ∀ l r, 0 ≤ l → l ≤ r → |driftAt X σ f r ω - driftAt X σ f l ω| ≤ C*(r-l) := by
  intro σ
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  obtain ⟨C,hc,hb⟩ := read_paths H a j n T t (second_test hf)
  refine ⟨1/2*C,by positivity,?_⟩
  filter_upwards [H.gaussian rfl,hb] with ω hx hy
  have h₁ : Continuous (fun s => (1/2:ℝ)*Gaussian.drift X f ω s) :=
    continuous_const.mul ((pair_cont (second_test hf)).comp (hx.comp continuous_real_toNNReal))
  have h₂ : ∀ s ∈ Ioc (0:ℝ) (endTime σ t ω : ℝ), |(1/2:ℝ)*Gaussian.drift X f ω s| ≤ 1/2*C := by
    intro s hs
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hh := hy.2 s
    rw [readAt,endTime_min ht,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)] at hh
    exact hh
  refine ⟨h₁,h₂,fun l r hl hr => ?_⟩
  rw [driftAt_eq ht ω (hl.trans hr),driftAt_eq ht ω hl]
  exact primitive_bound (NNReal.coe_nonneg _) hl hr h₁ (by positivity) h₂

theorem coord_data (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) :
    let σ := shapeStop X u a (2*γ) n T t
    Martingale (stoppedProcess (residual μ X f) σ) F P ∧
    (∀ s, MemLp (stoppedProcess (residual μ X f) σ s) 2 P) ∧
    ∀ r : ℝ, MemLp (readAt X σ f r) 2 P ∧ MemLp (driftAt X σ f r) 2 P ∧
      StronglyMeasurable[F r.toNNReal] (driftAt X σ f r) := by
  intro σ
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  have he : σ ≤ energyStop (rootRate u (2*γ)) n :=
    fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨hm,hM⟩ := fixed_martingale S hσ he hf
  refine ⟨hm,hM,fun r => ?_⟩
  have hy := read_adapted S.paths hσ hf r
  obtain ⟨C,_,hc⟩ := read_paths S.paths a (2*γ) n T t hf
  have hi : MemLp (readAt X σ f r) 2 P := by
    refine (memLp_const C).mono' ((hy.mono (F.le _)).aestronglyMeasurable) ?_
    filter_upwards [hc] with ω hω
    exact hω.2 r
  have eq : driftAt X σ f r = readAt X σ f r - (fun _ => Gaussian.pair μ f) -
      stoppedProcess (residual μ X f) σ r.toNNReal := by
    funext ω
    simp only [Pi.sub_apply,split_read μ]
    ring
  rw [eq]
  exact ⟨hi,(hi.sub (memLp_const _)).sub (hM _),
    (hy.sub stronglyMeasurable_const).sub (hm.1 _)⟩

end Unified.Theory09
