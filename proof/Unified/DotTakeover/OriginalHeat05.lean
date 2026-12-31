import Unified.DotTakeover.OriginalState05

/-! Actual moving heat reads. In the comparison below the measure and lag
both vary. We use the uniform kernel derivatives on a shorter time interval,
as in Unified/Local18/JumpBackward.lean. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.Local16.Original05
open Gaussian Stable ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
  {v u : Paths.Field Ω} {γ a : ℝ} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
  {L : Driver P F a} {c : Scheme a} {f : ℝ → ℝ}

open HeatStart
def probe (Y : Clock.Trajectory) (R x : ℝ) (t : ℝ≥0) :=
  evolve (Y t) (R-t) x

private theorem probe_limit {Y : Clock.Trajectory} {η : FiniteMeasure ℝ}
    {l : Filter ℝ≥0} {s : ℝ≥0} {R : ℝ} (hr : (s:ℝ) < R)
    (x : ℝ) (hl : l ≤ 𝓝 s) (hy : Tendsto Y l (𝓝 η)) :
    Tendsto (probe Y R x) l (𝓝 (evolve η (R-s) x)) := by
  obtain ⟨b,hsb,hb⟩ := exists_between hr
  obtain ⟨C,_,hc⟩ := MildKernel.bounds hb x
  have hs : (s:ℝ) ∈ Icc (0:ℝ) b := ⟨s.val_nonneg,hsb.le⟩
  let B := ‖-(1/2:ℝ)‖ * C
  have hvar (r : ℝ) (h : r ∈ Icc 0 b) (y : ℝ) :
      ‖MildKernel.φ R x r y - MildKernel.φ R x s y‖ ≤ B * ‖r - s‖ := by
    refine (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun t => MildKernel.φ R x t y)
      (f':=fun t => -(1/2:ℝ) * deriv (deriv (MildKernel.φ R x t)) y)
      (fun t (ht : t ∈ Icc (0:ℝ) b) => (MildKernel.time_deriv (ht.2.trans_lt hb) x y).hasDerivWithinAt)
      (fun t ht => ?_) hs h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (show ‖deriv (deriv (MildKernel.φ R x t)) y‖ ≤ C from
      (hc t ht y).2.2) (norm_nonneg _)
  have cont : Continuous (MildKernel.φ R x s) :=
    (continuous_heatKernel (sub_pos.mpr hr)).comp (continuous_const.sub continuous_id)
  have fixed := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le C
    cont (fun y => (hc _ hs y).1) hy
  have ht := (NNReal.continuous_coe.tendsto s).mono_left hl
  have mass := ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp hy
  have upper := (((ht.sub_const (s:ℝ)).norm).const_mul B).mul mass
  rw [sub_self,norm_zero,mul_zero,zero_mul] at upper
  have err : Tendsto (fun r => probe Y R x r - pair (Y r) (MildKernel.φ R x s)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ upper
    filter_upwards [ht.eventually (gt_mem_nhds hsb)] with r hrt
    have hr' : (r:ℝ) ∈ Icc (0:ℝ) b := ⟨r.val_nonneg,le_of_lt hrt⟩
    unfold probe evolve pair MildKernel.φ
    rw [← integral_sub (slice_integrable (Y r) (sub_pos.mpr (hr'.2.trans_lt hb)) x)
      (slice_integrable (Y r) (sub_pos.mpr hr) x)]
    exact Clock.pairing_bound (hvar _ hr') _
  simpa only [probe,pair,sub_add_cancel,zero_add,MildKernel.φ,HeatStart.evolve] using! err.add fixed

/-- A common event, chosen before the jump time, the terminal time,
and the centre. The same increment works at every heat lag. -/
def HeatIncrements (P : Measure Ω) (X : Paths.Process Ω) : Prop :=
  ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) ∧
    (∀ s : ℝ≥0, 0 < s → ∃ Δ : FiniteMeasure ℝ,
      Δ.toMeasure + (Function.leftLim (fun t => X t ω) s).toMeasure = (X s ω).toMeasure ∧
      ∀ R : ℝ, (s:ℝ) < R → ∀ x : ℝ,
        probe (fun t => X t ω) R x s - Function.leftLim (probe (fun t => X t ω) R x) s =
          evolve Δ (R-s) x) ∧
    ∀ R : ℝ, 0 < R → ∀ x : ℝ, ∀ s : ℝ≥0, (s:ℝ) < R →
      ContinuousWithinAt (probe (fun t => X t ω) R x) (Ioi s) s ∧
      (0 < s → Function.leftLim (probe (fun t => X t ω) R x) s ≤ probe (fun t => X t ω) R x s)

omit [IsProbabilityMeasure P] in
theorem Positive.heat (h : Positive P X) : HeatIncrements P X := by
  filter_upwards [h] with ω hw
  obtain ⟨hy,hj⟩ := hw
  have read (s : ℝ≥0) (hs : 0 < s) : ∃ Δ : FiniteMeasure ℝ,
      Δ.toMeasure + (Function.leftLim (fun t => X t ω) s).toMeasure = (X s ω).toMeasure ∧
      ∀ R : ℝ, (s:ℝ) < R → ∀ x : ℝ,
        probe (fun t => X t ω) R x s - Function.leftLim (probe (fun t => X t ω) R x) s =
          evolve Δ (R-s) x := by
    obtain ⟨Δ,hd⟩ := hj s hs
    refine ⟨Δ,hd,fun R hr x => ?_⟩
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
    rw [leftLim_eq_of_tendsto (probe_limit hr x nhdsWithin_le_nhds (hy.tendsto_nhdsLT_leftLim s))]
    unfold probe evolve
    rw [← hd,integral_add_measure (slice_integrable Δ (sub_pos.mpr hr) x)
      (slice_integrable _ (sub_pos.mpr hr) x),add_sub_cancel_right]
  refine ⟨hy,read,fun R _ x s hr => ⟨?_,fun hs => ?_⟩⟩
  · exact probe_limit hr x nhdsWithin_le_nhds (hy.isRightContinuous s).tendsto
  · obtain ⟨Δ,_,hd⟩ := read s hs
    rw [← sub_nonneg,hd R hr x]
    exact HeatStart.nonneg Δ _ _

theorem equation_heat [F.IsComplete P] [F.IsRightContinuous]
    (q : L.Equation c γ μ X u) : HeatIncrements P X :=
  (equation_positive q).heat

end Unified.Local16.Original05
