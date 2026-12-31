import Unified.Local18.BandUpper
import Unified.Local18.PointDescent
import Unified.Local18.BoxAccess
import Unified.ClockCutoff

/-! A single smooth compact test and p₁₂₈ provide the target
neighbourhood. The mass outside the compact core is not bounded. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

def siteTest (y : ℝ) : ℝ := Clock.bump y * heatKernel 128 y
def siteValue (η : FM) : ℝ := ∫ y, siteTest y ∂(η : Measure ℝ)
def target (M ε : ℝ) : Set FM :=
  {η | M < siteValue η ∧ moment η 128 < M + ε}

open scoped ContDiff in
theorem siteTest_smooth : Gaussian.IsTest siteTest := by
  have hk : ContDiff ℝ ∞ (heatKernel 128) := by
    unfold heatKernel
    simp only [ite_eq_left (by norm_num : (0:ℝ) < 128)]
    fun_prop
  exact ⟨Clock.bump.contDiff.mul hk, Clock.bump.hasCompactSupport.mul_right (f' := heatKernel 128)⟩

theorem siteTest_zero : siteTest 0 = heatKernel 128 0 := by
  rw [siteTest, Clock.bump.one_of_mem_closedBall (by simp [Clock.bump]), one_mul]

theorem siteTest_off {y : ℝ} (h : 2 ≤ |y|) : siteTest y = 0 := by
  rw [siteTest, Clock.bump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact h), zero_mul]

theorem siteTest_bounds (y : ℝ) : 0 ≤ siteTest y ∧ siteTest y ≤ heatKernel 128 y :=
  ⟨mul_nonneg Clock.bump.nonneg (heatKernel_nonneg _ _),
    mul_le_of_le_one_left (heatKernel_nonneg _ _) Clock.bump.le_one⟩

theorem site_integrable (η : FM) : Integrable siteTest (η : Measure ℝ) :=
  siteTest_smooth.1.continuous.integrable_of_hasCompactSupport siteTest_smooth.2

theorem measurable_pairing {g : ℝ → ℝ} (mg : Measurable g) (hg : ∀ x, 0 ≤ g x) :
    Measurable (fun η : FM => ∫ y, g y ∂(η : Measure ℝ)) := by
  have e (η : FM) : (∫ y, g y ∂(η : Measure ℝ)) =
      (∫⁻ y, ENNReal.ofReal (g y) ∂(η : Measure ℝ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg) mg.aestronglyMeasurable
  simp_rw [e]
  exact ((Measure.measurable_lintegral mg.ennreal_ofReal).comp measurable_subtypeVal).ennreal_toReal

theorem target_meas (M ε : ℝ) : MeasurableSet (target M ε) := by
  have a : Measurable siteValue :=
    measurable_pairing siteTest_smooth.1.continuous.measurable (fun y => (siteTest_bounds y).1)
  have b : Measurable (fun η => moment η 128) :=
    measurable_pairing (continuous_heatKernel (by norm_num : (0:ℝ) < 128)).measurable
      (heatKernel_nonneg _)
  exact (measurableSet_lt measurable_const a).inter (measurableSet_lt b measurable_const)

theorem kernel_core {t y : ℝ} (ht : 0 < t) (hy : |y| ≤ 2) :
    heatKernel t 2 ≤ heatKernel t y := by
  have h : y^2 ≤ (2:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [heatKernel, heatKernel, ite_eq_left ht, ite_eq_left ht]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg h) (by positivity))) (by positivity)

def siteCost := heatKernel 128 0 / heatKernel 1 2

theorem siteCost_pos : 0 < siteCost :=
  div_pos (heatKernel_pos (by norm_num) _) (heatKernel_pos zero_lt_one _)

theorem siteValue_le (η : FM) : siteValue η ≤ siteCost * HeatStart.evolve η 1 0 := by
  rw [siteValue, HeatStart.evolve, ← integral_const_mul]
  refine integral_mono (site_integrable η) ((HeatStart.slice_integrable η zero_lt_one 0).const_mul _) ?_
  intro y
  simp only [zero_sub, heatKernel_neg]
  rcases le_total 2 |y| with h | h
  · rw [siteTest_off h]
    exact mul_nonneg siteCost_pos.le (heatKernel_nonneg _ _)
  calc
    siteTest y ≤ heatKernel 128 0 := (siteTest_bounds y).2.trans (heatKernel_le_at_zero (by norm_num) y)
    _ = siteCost * heatKernel 1 2 := (div_mul_cancel₀ _ (heatKernel_pos zero_lt_one _).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernel_core zero_lt_one h) siteCost_pos.le

/-- Only a.e. spatial descent near 0 is needed. Add |x| outside the
estimate to obtain a continuous global majorant with the same value at 0. -/
theorem site_descent {Q : Kernel FM FM} [IsMarkovKernel Q] {μ : FM} {k γ C : ℝ}
    (bands : positiveBands Q k γ C) (hm : μ ≠ 0)
    (reg : ∀ᵐ η ∂Q μ, η ∈ regularMeasures) (hc : 0 ≤ C) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hw : 0 < HeatStart.evolve μ 1 0) :
    (Q μ).real badSite ≤ 2 * Real.exp (-bandRate C * HeatStart.evolve μ 1 0 ^ (1 - γ)) := by
  let W := HeatStart.evolve μ 1
  let B := fun x => 2 * Real.exp (-bandRate C * W x ^ (1 - γ)) + |x|
  have cw : Continuous W := (Mild.evolve_bounded μ zero_lt_one).1
  have cb : Continuous B := (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul ((Real.continuous_rpow_const (sub_pos.mpr hg').le).comp cw)))).add
    continuous_abs
  have h : ∀ᵐ x ∂(volume : Measure ℝ),
      (Q μ).real {η | (readProfile η x : ℝ) < W x / 2} ≤ B x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (bands μ hm)] with x hx
    by_cases hi : x ∈ Icc (-2:ℝ) 2
    · exact (descent_of_bands hc hg hg' reg (hx hi)).trans (le_add_of_nonneg_right (abs_nonneg _))
    have hn : 2 < |x| := lt_of_not_ge fun h => hi (abs_le.mp h)
    exact measureReal_le_one.trans ((by linarith : (1:ℝ) ≤ |x|).trans
      (le_add_of_nonneg_left (by positivity)))
  have p := point_descent cw cb (fun _ => by unfold B; positivity) h 0
  simp only [B, abs_zero, add_zero] at p
  refine (measureReal_mono ?_).trans p
  intro η hη
  change readProfile η 0 = 0 at hη
  change (readProfile η 0 : ℝ) < W 0 / 2
  rw [hη, NNReal.coe_zero]
  exact half_pos hw

theorem site_threshold {Q : Kernel FM FM} [IsMarkovKernel Q] {k γ C : ℝ}
    (bands : positiveBands Q k γ C) (reg : ∀ μ, μ ≠ 0 → ∀ᵐ η ∂Q μ, η ∈ regularMeasures)
    (hc : 0 ≤ C) (hg : 0 ≤ γ) (hg' : γ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ : FM, M < siteValue μ → (Q μ).real badSite ≤ 1/4 := by
  obtain ⟨N,hn⟩ := exp_power_cut (bandRate_pos hc) (sub_pos.mpr hg') 1
  have h := siteCost_pos
  refine ⟨siteCost * max 8 N, by positivity, ?_⟩
  intro μ hm
  have nz : μ ≠ 0 := by
    rintro rfl
    simp [siteValue] at hm
    exact (not_lt_of_ge (by positivity)) hm
  have w := (mul_lt_mul_iff_right₀ h).mp (hm.trans_le (siteValue_le μ))
  obtain ⟨h8,hN⟩ := max_lt_iff.mp w
  have p : 0 < HeatStart.evolve μ 1 0 := by linarith
  refine (site_descent bands nz (reg μ nz) hc hg hg' p).trans ?_
  have e := hn _ hN.le p
  rw [Real.rpow_one] at e
  nlinarith [Real.exp_pos (-bandRate C * HeatStart.evolve μ 1 0 ^ (1 - γ))]

end Unified.Local18
