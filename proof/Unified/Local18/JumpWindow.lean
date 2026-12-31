import Unified.Local18.JumpPole
import Unified.Local18.ClockSteps
import Unified.TailProjected

/-! The remaining compensated-integral transfer has precisely the root
moment signature of Local16.True. It is an explicit argument to keep
the two worktrees independently buildable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

open Stable Mild Gaussian
variable {b : Stable.Index} {N : MarkedPRM b P F} {γ : ℝ} {u : Paths.Field Ω}

def RootTransfer (N : MarkedPRM b P F) : Prop :=
  ∀ {H : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ},
    Compensated N (fun z => H z.1 z.2.1 z.2.2.1 * max z.2.2.2 0) I →
    (∀ T, (∫⁻ ω, amplitudeClock b H 0 T ω ^ (1/b.val) ∂P) < ∞) → Martingale I F P

omit m in
theorem pole_clock_le (b : Stable.Index) (γ : ℝ) (u : Paths.Field Ω) (ε x : ℝ)
    (T : ℝ≥0) (ω : Ω) :
    amplitudeClock b (fun ω s y => poleField γ u ε x s ω y) 0 T ω ≤
      Tail.clock b.val 0 1 (poleField γ u ε x) ω := by
  rw [← amplitudeClock_eq]
  let f := fun s => ∫⁻ y, ‖poleField γ u ε x s ω y‖ₑ ^ b.val
  let ν := (volume : Measure ℝ).comap NNReal.toReal
  change (∫⁻ s in Ioc 0 T, f s ∂ν) ≤ ∫⁻ s in Ioc 0 1, f s ∂ν
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono
  intro s
  by_cases h : s ∈ Ioc 0 T
  · rw [indicator_of_mem h]
    by_cases k : s ∈ Ioc (0:ℝ≥0) 1
    · rw [indicator_of_mem k]
    rw [indicator_of_notMem k]
    simp [f,poleField,integrand,onTime,k,ENNReal.zero_rpow_of_pos (zero_lt_one.trans b.property.1)]
  rw [indicator_of_notMem h]
  exact bot_le

variable [F.IsComplete P] [F.IsRightContinuous]

theorem jump_pole_root (h : LocalSolution N γ μ X u) {ε : ℝ}
    (he : ε ∈ Ioc (0:ℝ) 1) (x : ℝ) (T : ℝ≥0) :
    (∫⁻ ω, amplitudeClock b (fun ω s y => poleField γ u ε x s ω y) 0 T ω ^ (1/b.val) ∂P) < ∞ := by
  have hp := zero_lt_one.trans b.property.1
  refine lt_of_le_of_lt (b := ∫⁻ ω, 1 + Tail.clock b.val 0 1 (poleField γ u ε x) ω ∂P)
    (lintegral_mono ?_) ?_
  · intro ω
    have hl := pole_clock_le b γ u ε x T ω
    rcases le_total (amplitudeClock b (fun ω s y => poleField γ u ε x s ω y) 0 T ω) 1
      with low | high
    · exact (ENNReal.rpow_le_one low (one_div_nonneg.mpr hp.le)).trans le_self_add
    have e := ENNReal.rpow_le_rpow_of_exponent_le high ((div_le_one hp).mpr b.property.1.le)
    rw [ENNReal.rpow_one] at e
    exact e.trans (hl.trans le_add_self)
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact ENNReal.add_lt_top.mpr ⟨by simp,jump_pole_clock h he x⟩

theorem jump_restrict {ε x : ℝ} {t : ℝ≥0} (ht : t ≤ 1) {I J : ℝ≥0 → Ω → ℝ}
    (hi : Compensated N (timeMarkField γ u (onTime 1 (MildKernel.φ (1+ε) x))) I)
    (hj : Compensated N (timeMarkField γ u (onTime t (MildKernel.φ (1+ε) x))) J) :
    J t =ᵐ[P] I t := by
  have h := hi.sub (hi.after t)
  have e : timeMarkField γ u (onTime 1 (MildKernel.φ (1+ε) x)) -
      (futureSet t univ).indicator (timeMarkField γ u (onTime 1 (MildKernel.φ (1+ε) x))) =
      timeMarkField γ u (onTime t (MildKernel.φ (1+ε) x)) := by
    funext z
    simp only [Pi.sub_apply,indicator,mem_ofPred_eq,futureSet,mem_univ,and_true,timeMarkField,
      onTime,mem_Ioc]
    by_cases hs : t < z.2.1
    · simp [hs,not_le.mpr hs]
    simp [hs,le_of_not_gt hs,(le_of_not_gt hs).trans ht]
  rw [e] at h
  filter_upwards [hj.unique h] with ω hw
  simpa only [Pi.sub_apply,min_self,sub_self,sub_zero] using hw t

theorem jump_means (h : LocalSolution N γ μ X u) (tr : RootTransfer N) :
    PoleMeans P F X := by
  intro n x
  have ht : ((1:ℝ≥0):ℝ) < 1 + lag n := by simpa using (lag_mem n).1
  have sol := (jump_start_iff.mp h).2.1
  obtain ⟨I,hi,_⟩ := sol.smoothed 1 ht x
  have hm := tr (H := fun ω s y => poleField γ u (lag n) x s ω y) hi
    (jump_pole_root h (lag_mem n) x)
  refine ⟨_,(martingale_const F P (evolve μ (1+lag n) x)).add hm,?_⟩
  intro t h1
  obtain ⟨J,hj,eq⟩ := sol.smoothed t ((NNReal.coe_le_coe.mpr h1).trans_lt ht) x
  filter_upwards [eq,jump_restrict h1 hi hj] with ω hω hs
  rw [hω,hs]
  rfl

def jumpCosts (α : Index) (γ R C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {N : MarkedPRM α P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
    LocalSolution N γ μ X u → ∀ a b : ℝ, b-a = 1 →
    ∃ g : HeatGrid, SliceCosts P X a b R (α.val-α.val*γ) (α.val*γ) C g

def rootRule (α : Index) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (N : MarkedPRM α P F), RootTransfer N

theorem jumpSteps_of_costs {α : Index} {γ R C : ℝ} (hg : 1/α.val ≤ γ ∧ γ < 1)
    (hr : 0 < R ∧ Real.exp (-(R^2)/32) ≤ smallFee (α.val-α.val*γ)) (hc : 0 < C)
    (tr : rootRule.{v} α) (cost : jumpCosts.{v} α γ R C) : jumpSteps.{v} α γ R C := by
  intro Ω m P pr F ic ir D μ X u h a b hab
  obtain ⟨g,hs⟩ := cost h a b hab
  have pos := zero_lt_one.trans α.property.1
  have hj : 1 ≤ α.val*γ := by rw [mul_comm]; exact (div_le_iff₀ pos).mp hg.1
  exact steps_of_poles (jump_means h (tr D)) h.paths.adapted h.paths.initial h.paths.fixed
    (sub_pos.mpr (mul_lt_of_lt_one_right pos hg.2)) hj hc hr hs

theorem jump_clock_hit {α : Index} {G : ℝ → FM → FM} {γ k B R C : ℝ}
    (hg : 1/α.val ≤ γ ∧ γ < 1) (pair : jumpPairs.{v} α γ)
    (zero : jumpKernel.{v} (b := α) hg 1 0 = Measure.dirac 0)
    (zoom : ZoomInputs (jumpKernel.{v} (b := α) hg) G)
    (access : shapeAccess (jumpKernel.{v} (b := α) hg) G ∨
      zoomAccess (jumpKernel.{v} (b := α) hg) G)
    (bands : positiveBands (jumpKernel.{v} (b := α) hg 1) k γ B)
    (hr : 0 < R ∧ Real.exp (-(R^2)/32) ≤ smallFee (α.val-α.val*γ))
    (hc : 0 < C) (hb : 0 ≤ B) (tr : rootRule.{v} α) (cost : jumpCosts.{v} α γ R C) :
    ∃ U : ℝ, 0 ≤ U ∧ (∀ μ, unitProbability (jumpKernel.{v} (b := α) hg 1) μ ≤ U * weight μ) ∧
      boxLower (jumpKernel.{v} (b := α) hg 1) :=
  canonical_thermal_hit_estimates.{v}
    (Or.inr ⟨α,hg,rfl,pair,jumpSteps_of_costs hg hr hc tr cost⟩) zero zoom access bands hr.1 hc hb

end Unified.Local18
