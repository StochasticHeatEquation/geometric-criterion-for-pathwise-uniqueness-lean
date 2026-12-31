import Unified.Local18.DriverHit

/-! Survival itself uses a single solution. The constants are chosen
before the probability space, the finite start (possibly zero), and
the unit interval. There is no comparison or zoom assumption here. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

def singleSurvival (P : Measure Ω) (X : Paths.Process Ω) (μ : FM) (R A : ℝ) : Prop :=
  ∀ a b : ℝ, b-a = 1 →
    (P.map (X 1)).real {η | 0 < (η : Measure ℝ) (Icc a b)} ≤
      A * ∫ y, (∫ x in Ioo (a-4*R) (b+4*R), heatKernel 1 (y-x)) ∂(μ : Measure ℝ)

def survivalPrice (d j C : ℝ) :=
  crossingCost (barrierStart d j C)⁻¹ (stepRatio d) (4 * smallFee d)

theorem survival_price_pos (d j : ℝ) {C : ℝ} (hc : 0 < C) : 0 < survivalPrice d j C :=
  crossingCost_pos (inv_pos.mpr (barrier_pos hc d j)) (contraction_rate d)

theorem single_survival {α R C d j : ℝ} (q : PoleMeans P F X) (h : Paths.PathData P F α μ X u)
    (hr : 4 ≤ R) (hc : 0 < C) (hd : 0 < d) (hj : 1 ≤ j)
    (wide : Real.exp (-(R^2)/32) ≤ smallFee d)
    (price : clockFactor d * nearPrice R (d+j) j ≤ C)
    (data : ∀ a b : ℝ, b-a = 1 → ∃ g : HeatGrid, WindowData P X u a b R d j C g) :
    singleSurvival P X μ R (survivalPrice d j C) := by
  intro a b hab
  obtain ⟨g,hw⟩ := data a b hab
  obtain ⟨s⟩ := window_steps q h hr hab hd hj hc wide price hw
  simpa only [survivalPrice,heatCharge,stepTime,pow_zero,Real.sqrt_one,mul_one] using
    thermal_survival hd hj hc h.initial ((h.adapted 1).mono (F.le _) le_rfl) s

theorem white_survival {γ : ℝ} (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) :
    ∃ R A : ℝ, 4 ≤ R ∧ 0 < A ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {W : WhiteNoise P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
        Gaussian.Solution W γ μ X u → singleSurvival P X μ R A := by
  obtain ⟨R,C,hr,hc,wide,price⟩ := choose_constants 2 γ
  refine ⟨R,survivalPrice (2-2*γ) (2*γ) C,hr,survival_price_pos _ _ hc,?_⟩
  intro Ω m P pr F ic ir W μ X u h
  refine single_survival (white_means h) h.paths hr hc (by linarith [hg.2])
    (by linarith [hg.1]) wide (by rw [sub_add_cancel]; exact price) ?_
  intro a b hab
  obtain ⟨g,hs⟩ := white_splits hg hr hc h a b hab
  exact ⟨g,window_data_of_split (white_evolution (white_start_iff.mp h).2) (white_means h) hc hs⟩

theorem jump_survival {α : Stable.Index} {γ : ℝ} (hg : 1/α.val ≤ γ ∧ γ < 1)
    (tr : rootRule.{v} α) :
    ∃ R A : ℝ, 4 ≤ R ∧ 0 < A ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {N : Stable.MarkedPRM α P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
        Stable.LocalSolution N γ μ X u → singleSurvival P X μ R A := by
  obtain ⟨R,C,hr,hc,wide,price⟩ := choose_constants α.val γ
  refine ⟨R,survivalPrice (α.val-α.val*γ) (α.val*γ) C,hr,survival_price_pos _ _ hc,?_⟩
  intro Ω m P pr F ic ir N μ X u h
  have pos := zero_lt_one.trans α.property.1
  have hj : 1 ≤ α.val*γ := by rw [mul_comm]; exact (div_le_iff₀ pos).mp hg.1
  refine single_survival (jump_means h (tr N)) h.paths hr hc
    (sub_pos.mpr (mul_lt_of_lt_one_right pos hg.2)) hj wide
    (by rw [sub_add_cancel]; exact price) ?_
  intro a b hab
  obtain ⟨g,hs⟩ := jump_splits hg tr hr hc h a b hab
  exact ⟨g,window_data_of_split (jump_evolution (jump_start_iff.mp h).2)
    (jump_means h (tr N)) hc hs⟩

theorem canonical_driver_upper {K : ℝ≥0 → Kernel FM FM} {γ k B : ℝ}
    (data : powerDrivers.{v} K γ) (zero : K 1 0 = Measure.dirac 0)
    (me : MeasurableSet unitEvent) (bands : positiveBands (K 1) k γ B) (hb : 0 ≤ B) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ μ, unitProbability (K 1) μ ≤ U * weight μ := by
  obtain ⟨R,C,hr,hc,win⟩ := windows_of_drivers data
  exact canonical_thermal_upper (steps_of_windows win hr hc) zero me bands (by linarith) hc hb

end Unified.Local18
