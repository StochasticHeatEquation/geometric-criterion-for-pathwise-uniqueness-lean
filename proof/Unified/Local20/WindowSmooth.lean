import Unified.Local20.WindowLocal
import Unified.MildIdentities
import Unified.RenewGrid

/-! Positivity for the process obtained by testing the original positive
measure against a backward heat kernel, including at random times. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open Stable Mild HeatStart
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}
open MildKernel
variable {r y : ℝ}

theorem smooth_at (px : Stable.LocalSolution D γ μ X u) (hr : (T:ℝ) < r)
    (hi : Compensated D (timeMarkField γ u (onTime T (φ r y))) I)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, evolve (X t ω) (r-t) y = evolve μ r y + I t ω := by
  obtain ⟨J,hj,he⟩ := px.smoothed t ((NNReal.coe_le_coe.mpr ht).trans_lt hr) y
  have hk := hi.sub (hi.after_stop (τ := fun _ => t) (isStoppingTime_const F t))
  have eq : timeMarkField γ u (onTime T (φ r y)) -
      (later (fun _ => t)).indicator (timeMarkField γ u (onTime T (φ r y))) =
      timeMarkField γ u (onTime t (φ r y)) := by
    funext z
    by_cases hz : z.2.1 ≤ t
    · simp [timeMarkField,onTime,indicator,later,hz,hz.trans ht,not_lt.mpr hz]
    · simp [timeMarkField,onTime,indicator,later,hz,lt_of_not_ge hz]
  rw [eq] at hk
  filter_upwards [he,hk.unique hj] with ω hw hω
  simpa only [← hω t,Pi.sub_apply,min_self,sub_self,sub_zero] using hw

theorem smooth_countable (px : Stable.LocalSolution D γ μ X u) (hr : (T:ℝ) < r)
    (hi : Compensated D (timeMarkField γ u (onTime T (φ r y))) I)
    (hf : (range τ).Countable) (ht : ∀ ω, τ ω ≤ T) :
    ∀ᵐ ω ∂P, evolve (X (τ ω) ω) (r-τ ω) y = evolve μ r y + I (τ ω) ω := by
  have h (t) (hs : t ∈ range τ) : ∀ᵐ ω ∂P, evolve (X t ω) (r-t) y = evolve μ r y + I t ω := by
    obtain ⟨w,rfl⟩ := hs
    exact smooth_at px hr hi (ht w)
  filter_upwards [(ae_ball_iff hf).mpr h] with ω hw
  exact hw _ (mem_range_self ω)

theorem smooth_positive (px : Stable.LocalSolution D γ μ X u) (hr : (T:ℝ) < r)
    (hi : Compensated D (timeMarkField γ u (onTime T (φ r y))) I)
    (ht : ∀ ω, τ ω ≤ T) : ∀ᵐ ω ∂P, 0 ≤ evolve μ r y + I (τ ω) ω := by
  let q := fun n ω => min (Shift.up τ n ω) T
  have hm (n) : (range (q n)).Countable :=
    ((Shift.up_count τ n).image (fun x => min x T)).mono
      (by rintro _ ⟨ω,rfl⟩; exact ⟨_,mem_range_self ω,rfl⟩)
  have hu := hi.isIntegral.unique (D.integral_spec hi.localCost hi.predictable)
  filter_upwards [hu,ae_all_iff.mpr fun n => smooth_countable px hr hi (hm n)
    (fun _ => min_le_right ..)] with ω hw he
  have hc : IsCadlag (fun t => I t ω) := by
    rw [show (fun t => I t ω) = (fun t => D.integral hi.localCost hi.predictable t ω) from
      funext hw]
    exact D.integral_cadlag _ _ _
  have hs : Tendsto (fun n => q n ω) atTop (𝓝[≥] (τ ω)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [min_eq_left (ht ω)] using
      (Shift.up_limit τ ω).min (tendsto_const_nhds (x := T)),
      Eventually.of_forall fun n => le_min (Shift.up_lo τ n ω) (ht ω)⟩
  have hl := (continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous _)).tendsto.comp hs
  refine ge_of_tendsto (tendsto_const_nhds.add hl) (Eventually.of_forall fun n => ?_)
  change 0 ≤ evolve μ r y + I (q n ω) ω
  rw [← he n]
  exact HeatStart.nonneg _ _ _

end Unified.Local20.Window
#print axioms Unified.Local20.Window.smooth_positive
