import Unified.Local18.DriftIdentity

/-! Conditional exponential identity on physical subintervals. In
particular the multiplier can be the indicator of the surviving past. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ} {s t : ℝ≥0}

def windowExp (X : Paths.Process Ω) (a b R : ℝ) (n : ℕ) (l : ℝ)
    (s : ℝ≥0) (ω : Ω) := Real.exp (-(l * backwardWindow X a b R n s ω))

omit m in
theorem backward_nonneg (X : Paths.Process Ω) (a b R : ℝ) (n : ℕ) (s : ℝ≥0) (ω : Ω) :
    0 ≤ backwardWindow X a b R n s ω := by
  unfold backwardWindow
  split_ifs
  · exact integral_nonneg fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _
  exact measureReal_nonneg

theorem window_exp_ad (ad : Adapted F X) (a b R : ℝ) (n : ℕ) (l : ℝ) (s : ℝ≥0) :
    Measurable[F (stepIndex n s)] (windowExp X a b R n l s) := by
  unfold windowExp
  rw [backward_read]
  exact (measurable_const.mul ((reading_meas measurableSet_Ioo _).comp (ad _))).neg.exp

theorem window_exp_int (ad : Adapted F X) (a b R : ℝ) (n : ℕ) (hl : 0 < l) (s : ℝ≥0) :
    Integrable (windowExp X a b R n l s) P := by
  refine Integrable.of_bound ((window_exp_ad ad a b R n l s).mono
    (F.le _) le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [windowExp, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl.le (backward_nonneg ..)))

variable [F.IsComplete P] [F.IsRightContinuous]

theorem cut_difference (h : Evolution p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) (hst : s ≤ t) (ht : (t:ℝ) ≤ stepTime n/2) :
    ∀ᵐ ω ∂P,
      (∫ v in Ioc (stepIndex n s:ℝ) (stepIndex n t:ℝ),
        obsRate X u p.a p.j (testWindow a b R n hl) (windowPole n) v ω) =
      testDrift X u p.a p.j a b R n hl t ω - testDrift X u p.a p.j a b R n hl s ω := by
  have i := (obs_integrable h.paths (true_price h (testWindow a b R n hl)
    (pole_cut n ht))).prod_left_ae
  have h₀ := index_mono n (show 0 ≤ s from bot_le)
  rw [start_zero] at h₀
  have hs := NNReal.coe_le_coe.mpr h₀
  have hd : Ioc (startAt n:ℝ) (stepIndex n t:ℝ) \ Ioc (startAt n:ℝ) (stepIndex n s:ℝ) =
      Ioc (stepIndex n s:ℝ) (stepIndex n t:ℝ) := by
    ext v
    simp only [mem_Ioc,Set.mem_sdiff]
    grind
  filter_upwards [i] with ω hi
  rw [← hd]
  exact setIntegral_sdiff measurableSet_Ioc (hi.mono_measure (rate_sub n t))
    (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr (index_mono n hst)))

theorem window_balance (h : Evolution p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) (hst : s ≤ t) (ht : (t:ℝ) ≤ stepTime n/2)
    {B : Set Ω} (hb : MeasurableSet[F (stepIndex n s)] B) :
    (∫ ω in B, windowExp X a b R n l t ω ∂P) = (∫ ω in B, windowExp X a b R n l s ω ∂P) +
      ((∫ ω in B, testDrift X u p.a p.j a b R n hl t ω ∂P) -
        ∫ ω in B, testDrift X u p.a p.j a b R n hl s ω ∂P) := by
  have hs := (NNReal.coe_le_coe.mpr hst).trans ht
  have e := drift_balance h.tilt h.paths (true_price h (testWindow a b R n hl)
    (pole_cut n ht)) (index_mono n hst) (pole_cut n ht) hb
  have ee (v : ℝ≥0) (hv : (v:ℝ) ≤ stepTime n/2) :
      (∫ ω in B, ((testWindow a b R n hl).flow (windowPole n-stepIndex n v)).test
        (X (stepIndex n v) ω) ∂P) = ∫ ω in B, windowExp X a b R n l v ω ∂P :=
    integral_congr_ae (ae_of_all _ (test_window X a b R n hl hv))
  rw [ee t ht,ee s hs] at e
  refine e.trans (congrArg (_ + ·) ?_)
  rw [← integral_sub (drift_integrable h a b R n hl ht).integrableOn
    (drift_integrable h a b R n hl hs).integrableOn]
  exact integral_congr_ae (ae_restrict_of_ae (cut_difference h a b R n hl hst ht))

theorem window_expectation (h : Evolution p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) (ht : (t:ℝ) ≤ stepTime n/2)
    {B : Set Ω} (hb : MeasurableSet[F (stepIndex n 0)] B) :
    (∫ ω in B, windowExp X a b R n l t ω ∂P) = (∫ ω in B, windowExp X a b R n l 0 ω ∂P) +
      l^p.a * ∫ ω in B, (windowDrift X u a b R p.a p.j n l t ω).toReal ∂P := by
  have e := window_balance h a b R n hl (show 0 ≤ t from bot_le) ht hb
  have z : testDrift X u p.a p.j a b R n hl 0 = 0 := by
    ext ω
    simp [testDrift,start_zero]
  simp only [z,Pi.zero_apply,integral_zero,sub_zero] at e
  rw [e,← integral_const_mul]
  refine congrArg (_ + ·) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (drift_identity h a b R n hl ht)] with ω hw
  simpa only [ENNReal.toReal_ofReal (test_drift_nonneg ..),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hl.le p.a)] using congrArg ENNReal.toReal hw

end Unified.Local18
