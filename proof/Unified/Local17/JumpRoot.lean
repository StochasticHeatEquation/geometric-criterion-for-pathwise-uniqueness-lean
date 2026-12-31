/- Adapted from Local18/JumpWindow.lean at fe550e5f4 for all positive lags. -/
import Unified.Local17.JumpCost
import Unified.Local17.Root16True
import Unified.TailProjected

/-! The full root moment for every horizon supplies the pinned
Local16.True martingale theorem. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local17.Poles
local notation "FM" => FiniteMeasure ℝ
universe v

variable {S : ℝ≥0} {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

open Stable Mild Gaussian
variable {b : Stable.Index} {N : MarkedPRM b P F} {γ : ℝ} {u : Paths.Field Ω}

omit m in
theorem pole_clock_le (b : Stable.Index) (γ : ℝ) (u : Paths.Field Ω) (ε x : ℝ)
    (T : ℝ≥0) (ω : Ω) :
    amplitudeClock b (fun ω s y => poleField S γ u ε x s ω y) 0 T ω ≤
      Tail.clock b.val 0 S (poleField S γ u ε x) ω := by
  rw [← amplitudeClock_eq]
  let f := fun s => ∫⁻ y, ‖poleField S γ u ε x s ω y‖ₑ ^ b.val
  let ν := (volume : Measure ℝ).comap NNReal.toReal
  change (∫⁻ s in Ioc 0 T, f s ∂ν) ≤ ∫⁻ s in Ioc 0 S, f s ∂ν
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono
  intro s
  by_cases h : s ∈ Ioc 0 T
  · rw [indicator_of_mem h]
    by_cases k : s ∈ Ioc (0:ℝ≥0) S
    · rw [indicator_of_mem k]
    rw [indicator_of_notMem k]
    simp [f,poleField,integrand,onTime,k,ENNReal.zero_rpow_of_pos (zero_lt_one.trans b.property.1)]
  rw [indicator_of_notMem h]
  exact bot_le

variable [F.IsComplete P] [F.IsRightContinuous]

theorem jump_pole_root (h : LocalSolution N γ μ X u) {ε : ℝ}
    (hS : 0 < S) (he : 0 < ε) (x : ℝ) (T : ℝ≥0) :
    (∫⁻ ω, amplitudeClock b (fun ω s y => poleField S γ u ε x s ω y) 0 T ω ^ (1/b.val) ∂P) < ∞ := by
  have hp := zero_lt_one.trans b.property.1
  refine lt_of_le_of_lt (b := ∫⁻ ω, 1 + Tail.clock b.val 0 S (poleField S γ u ε x) ω ∂P)
    (lintegral_mono ?_) ?_
  · intro ω
    have hl := pole_clock_le (S:=S) b γ u ε x T ω
    rcases le_total (amplitudeClock b (fun ω s y => poleField S γ u ε x s ω y) 0 T ω) 1
      with low | high
    · exact (ENNReal.rpow_le_one low (one_div_nonneg.mpr hp.le)).trans le_self_add
    have e := ENNReal.rpow_le_rpow_of_exponent_le high ((div_le_one hp).mpr b.property.1.le)
    rw [ENNReal.rpow_one] at e
    exact e.trans (hl.trans le_add_self)
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact ENNReal.add_lt_top.mpr ⟨by simp,jump_pole_clock h hS he x⟩

theorem jump_restrict {ε x : ℝ} {t : ℝ≥0} (ht : t ≤ S) {I J : ℝ≥0 → Ω → ℝ}
    (hi : Compensated N (timeMarkField γ u (onTime S (MildKernel.φ ((S:ℝ)+ε) x))) I)
    (hj : Compensated N (timeMarkField γ u (onTime t (MildKernel.φ ((S:ℝ)+ε) x))) J) :
    J t =ᵐ[P] I t := by
  have h := hi.sub (hi.after t)
  have e : timeMarkField γ u (onTime S (MildKernel.φ ((S:ℝ)+ε) x)) -
      (futureSet t univ).indicator (timeMarkField γ u (onTime S (MildKernel.φ ((S:ℝ)+ε) x))) =
      timeMarkField γ u (onTime t (MildKernel.φ ((S:ℝ)+ε) x)) := by
    funext z
    simp only [Pi.sub_apply,indicator,mem_ofPred_eq,futureSet,mem_univ,and_true,timeMarkField,
      onTime,mem_Ioc]
    by_cases hs : t < z.2.1
    · simp [hs,not_le.mpr hs]
    simp [hs,le_of_not_gt hs,(le_of_not_gt hs).trans ht]
  rw [e] at h
  filter_upwards [hj.unique h] with ω hw
  simpa only [Pi.sub_apply,min_self,sub_self,sub_zero] using hw t

end Unified.Local17.Poles

#check Unified.Local17.Poles.pole_clock_le
#print axioms Unified.Local17.Poles.pole_clock_le
#check Unified.Local17.Poles.jump_pole_root
#print axioms Unified.Local17.Poles.jump_pole_root
#check Unified.Local17.Poles.jump_restrict
#print axioms Unified.Local17.Poles.jump_restrict
