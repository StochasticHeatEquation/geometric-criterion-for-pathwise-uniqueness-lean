import Unified.Local18.NearClock
import Unified.Local18.FarHeat
import Unified.Local18.HeatMaximum

/-! A unit-time survival estimate from the local thermal inputs in
25b7dffd interval-power-survival-proof. The exit charge is formulated
for the running supremum, including equality, so there is no need
to assume that the supremum occurs at a path value. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

def heatCharge (a b R : ℝ) (n : ℕ) (η : FM) : ℝ :=
  ∫ y, (∫ x in Ioo (a - 4*R*Real.sqrt (stepTime n)) (b + 4*R*Real.sqrt (stepTime n)),
    heatKernel (stepTime n) (y-x)) ∂(η : Measure ℝ)

/-- Clipping at one preserves the survival event and avoids an additional
integrability premise for terminal mass. -/
def endMass (a b : ℝ) (η : FM) : ℝ := min 1 ((η : Measure ℝ).real (Icc a b))

theorem measurable_endMass (a b : ℝ) : Measurable (endMass a b) :=
  measurable_const.min
    ((Measure.measurable_coe measurableSet_Icc).comp measurable_subtypeVal).ennreal_toReal

theorem endMass_nonneg (a b : ℝ) (η : FM) : 0 ≤ endMass a b η :=
  le_min zero_le_one measureReal_nonneg

theorem endMass_pos (a b : ℝ) (η : FM) :
    0 < endMass a b η ↔ 0 < (η : Measure ℝ) (Icc a b) := by
  rw [endMass, lt_min_iff, and_iff_right zero_lt_one]
  constructor
  · intro h
    exact pos_of_ne_zero fun e => h.ne' (by simp [Measure.real, e])
  exact fun h => ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

variable {Ω : Type v} [mΩ : MeasurableSpace Ω]

def liveHeat (P : Measure Ω) (X : ℝ≥0 → Ω → FM) (alive : ℕ → Set Ω)
    (a b R : ℝ) (n : ℕ) :=
  ∫ ω in alive n, heatCharge a b R n (X (1-stepTime n).toNNReal ω) ∂P

theorem liveHeat_nonneg (P : Measure Ω) (X : ℝ≥0 → Ω → FM) (alive : ℕ → Set Ω)
    (a b R : ℝ) (n : ℕ) : 0 ≤ liveHeat P X alive a b R n :=
  integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _

theorem liveHeat_start {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → FM}
    {alive : ℕ → Set Ω} {μ : FM} (h : alive 0 = univ) (init : ∀ᵐ ω ∂P, X 0 ω = μ)
    (a b R : ℝ) : liveHeat P X alive a b R 0 = heatCharge a b R 0 μ := by
  rw [liveHeat, h, setIntegral_univ, show (1-stepTime 0).toNNReal = 0 by simp [stepTime]]
  refine (integral_congr_ae (g := fun _ => heatCharge a b R 0 μ) ?_).trans (by simp)
  exact init.mono fun ω hw => congrArg _ hw

/-- Backward heat test, held constant beyond the horizon. -/
def backwardWindow (X : ℝ≥0 → Ω → FM) (a b R : ℝ) (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if (s:ℝ) < stepTime n then
    ∫ y, windowHeat (heatWindow a b R n) (stepTime n - s) y
      ∂(X (1-stepTime n+s).toNNReal ω : Measure ℝ)
  else (X 1 ω : Measure ℝ).real (heatWindow a b R n)

omit mΩ in
theorem backward_start (X : ℝ≥0 → Ω → FM) (a b R : ℝ) (n : ℕ) :
    backwardWindow X a b R n 0 =
      fun ω => heatCharge a b R n (X (1-stepTime n).toNNReal ω) := by
  funext ω
  rw [backwardWindow, NNReal.coe_zero, ite_eq_left (stepTime_pos n), sub_zero, add_zero]
  rfl

omit mΩ in
theorem backward_end (X : ℝ≥0 → Ω → FM) (a b R : ℝ) (n : ℕ) (ω : Ω) :
    backwardWindow X a b R n (stepTime n).toNNReal ω =
      (X 1 ω : Measure ℝ).real (heatWindow a b R n) := by
  rw [backwardWindow, Real.coe_toNNReal _ (stepTime_pos n).le, ite_eq_right (lt_irrefl _)]

theorem terminal_comparison {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → FM}
    {a b R : ℝ} {n : ℕ} {F : Filtration ℝ≥0 mΩ}
    (hr : 0 < R) (mx : Measurable (X 1))
    (mart : Martingale (backwardWindow X a b R n) F P) :
    (∫ ω, endMass a b (X 1 ω) ∂P) ≤
      ∫ ω, heatCharge a b R n (X (1-stepTime n).toNNReal ω) ∂P := by
  have e := mart.setIntegral_eq (show (0:ℝ≥0) ≤ (stepTime n).toNNReal from bot_le) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, backward_start] at e
  rw [e]
  have iy : Integrable (fun ω => endMass a b (X 1 ω)) P := by
    refine (integrable_const (1:ℝ)).mono' ((measurable_endMass a b).comp mx).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => (Real.norm_of_nonneg (endMass_nonneg a b (X 1 ω))).le.trans
      (min_le_left _ _)
  refine integral_mono iy (mart.integrable _) ?_
  intro ω
  rw [backward_end]
  have pos : 0 < 4*R*Real.sqrt (stepTime n) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (stepTime_pos n))
  refine (min_le_right _ _).trans (measureReal_mono ?_)
  rintro x ⟨l,u⟩
  exact ⟨by linarith, by linarith⟩

def observedExit (P : Measure Ω) (X : ℝ≥0 → Ω → FM) (a b R d j C : ℝ)
    (alive : ℕ → Set Ω) (n : ℕ) : Prop :=
  ∃ F : Filtration ℝ≥0 mΩ,
    Martingale (backwardWindow X a b R n) F (P.restrict (alive n)) ∧
    ∃ u : ℕ → ℝ≥0, (∀ i, (u i : ℝ) ≤ stepTime n / 2) ∧
      ∀ c : ℝ, 0 < c → c < barrier d j C n →
        ∀ᵐ ω ∂P.restrict (alive n), ω ∉ alive (n+1) →
          ∃ i, c ≤ backwardWindow X a b R n (u i) ω

theorem exit_mean {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → FM}
    {a b R d j C : ℝ} {n : ℕ} {alive : ℕ → Set Ω}
    (h : observedExit P X a b R d j C alive n) :
    (P.restrict (alive n)).real (alive (n+1))ᶜ * barrier d j C n ≤
      liveHeat P X alive a b R n := by
  obtain ⟨F,mart,u,hu,cross⟩ := h
  have lim (i : ℕ) : u i ≤ (stepTime n).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (stepTime_pos n).le]
    linarith [hu i, stepTime_pos n]
  have hn : 0 ≤ᵐ[P.restrict (alive n)] backwardWindow X a b R n (stepTime n).toNNReal :=
    ae_of_all _ fun ω => (show 0 ≤ backwardWindow X a b R n (stepTime n).toNNReal ω by
      rw [backward_end]; exact measureReal_nonneg)
  have e := running_maximum (E := (alive (n+1))ᶜ) mart _ hn u lim cross
  rw [backward_start] at e
  exact e

/-- Per-step hypotheses, integrated against the paths that have not
exited before the step. The average inequality and the terminal mean
use the backward tests for A_(n+1) and A_n respectively. -/
structure ThermalSteps (P : Measure Ω) (X : ℝ≥0 → Ω → FM) (a b R d j C : ℝ) where
  radius_ok : 0 < R ∧ Real.exp (-(R^2)/32) ≤ smallFee d
  alive : ℕ → Set Ω
  start : alive 0 = univ
  meas : ∀ n, MeasurableSet (alive n)
  exit : ∀ n, observedExit P X a b R d j C alive n
  averages : ∀ n, let m := liveHeat P X alive a b R n
                  ∃ (W : Measure (Ω × ℝ × ℝ)) (_ : IsFiniteMeasure W) (f : Ω × ℝ × ℝ → ℝ)
                    (V : Measure (ℝ × ℝ)), (∀ᵐ z ∂W, 0 ≤ f z) ∧ Integrable f W ∧
                    Integrable (fun z => f z ^ j) W ∧
                    (∫ z, f z ^ j ∂W) ≤ C * barrier d j C n ^ d * m ∧
                    W.real univ ≤ stepTime n * m ∧
                    (∀ᵐ z ∂V, 0 < z.1 ∧ z.1 ≤ stepTime n ∧ z.2 ∉ nearWindow a b R n) ∧
                    Integrable (fun z => windowHeat (heatWindow a b R n) z.1 z.2) V ∧
                    (∫ z, windowHeat (heatWindow a b R n) z.1 z.2 ∂V) ≤ stepTime n * m ∧
                    (stepTime n / 2) * liveHeat P X alive a b R (n+1) ≤
                      (∫ z, f z ∂W) + farMean a b R n V

theorem thermal_survival {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → FM}
    {μ : FM} {a b R d j C : ℝ} (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (mx : Measurable (X 1))
    (s : ThermalSteps P X a b R d j C) :
    (P.map (X 1)).real {η | 0 < (η : Measure ℝ) (Icc a b)} ≤
      crossingCost (barrierStart d j C)⁻¹ (stepRatio d) (4 * smallFee d) * heatCharge a b R 0 μ := by
  have hp := barrier_pos hc d j
  have pq := zero_lt_one.trans (ratio_gt_one hd)
  have bp (n : ℕ) : 0 < barrier d j C n := by unfold barrier; positivity
  let Z := fun n => (s.alive (n+1))ᶜ.indicator (fun _ => barrier d j C n)
  have steps : CrossingSteps P (fun ω => endMass a b (X 1 ω)) (heatCharge a b R 0 μ)
      (barrierStart d j C)⁻¹ (stepRatio d) (4 * smallFee d) := by
    refine ⟨s.alive,s.start,s.meas,liveHeat P X s.alive a b R,
      (liveHeat_start s.start init a b R).le,Z,?_,?_,?_,?_,?_,?_⟩
    · intro n
      exact ae_of_all _ fun ω => indicator_nonneg (fun _ _ => (bp n).le) _
    · intro n
      exact (integrable_const _).indicator (s.meas _).compl
    · intro n
      unfold Z
      rw [integral_indicator_const _ (s.meas _).compl, smul_eq_mul]
      exact exit_mean (s.exit n)
    · intro n
      refine ae_of_all _ fun ω he => ?_
      unfold Z
      rw [indicator_of_mem (show ω ∈ (s.alive (n+1))ᶜ from he), barrier, inv_pow]
      exact le_of_eq (by field_simp)
    · intro n
      obtain ⟨W,fin,f,V,hf,hi,hi',clock,mass,supp,iv,mean,avg⟩ := s.averages n
      exact from_averages hd hj hc (liveHeat_nonneg _ _ _ _ _ _ _) (integral_nonneg_of_ae hf)
        (clock_near hj hf hi hi' clock mass)
        (far_accumulated s.radius_ok.1 s.radius_ok.2 supp iv mean) avg
    intro n
    obtain ⟨F,mart,_⟩ := s.exit n
    exact terminal_comparison s.radius_ok.1 mx mart
  have e : {η : FM | 0 < (η : Measure ℝ) (Icc a b)} = {η | 0 < endMass a b η} :=
    Set.ext fun η => (endMass_pos a b η).symm
  rw [e, map_measureReal_apply mx (measurableSet_lt measurable_const (measurable_endMass a b))]
  have iy : Integrable (fun ω => endMass a b (X 1 ω)) P := by
    refine (integrable_const (1:ℝ)).mono' ((measurable_endMass a b).comp mx).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => (Real.norm_of_nonneg (endMass_nonneg a b (X 1 ω))).le.trans
      (min_le_left _ _)
  exact crossing_survival steps (inv_pos.mpr hp) (ratio_gt_one hd) (contraction_rate d)
    ((measurable_endMass a b).comp mx) iy (fun _ => endMass_nonneg _ _ _)

def thermalData (Q : Kernel FM FM) (R d j C : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 → ∀ a b : ℝ, b - a = 1 →
    ∃ (Ω : Type v) (_m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ≥0 → Ω → FM), (∀ᵐ ω ∂P, X 0 ω = μ) ∧ Measurable (X 1) ∧ P.map (X 1) = Q μ ∧
        Nonempty (ThermalSteps P X a b R d j C)

theorem survival_from_thermal {Q : Kernel FM FM} {R d j C : ℝ}
    (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C) (data : thermalData.{v} Q R d j C) :
    positiveSurvival Q (crossingCost (barrierStart d j C)⁻¹ (stepRatio d) (4 * smallFee d)) R := by
  intro μ hm a b hab
  obtain ⟨Ω,m,P,pr,X,init,mx,law,⟨s⟩⟩ := data μ hm a b hab
  rw [← law]
  simpa only [heatCharge, stepTime, pow_zero, Real.sqrt_one, mul_one] using
    thermal_survival hd hj hc init mx s

end Unified.Local18
