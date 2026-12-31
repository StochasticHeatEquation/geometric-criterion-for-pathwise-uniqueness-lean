import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Unified.Laplace30.HeatDifference
import Unified.HeatLimit

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Theory12 Unified.HeatStart
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.WhiteGrid
open Shift.Endpoint
set_option maxHeartbeats 1200000
variable {g : ℝ → ℝ}

variable {ν : FiniteMeasure ℝ} {v : ℝ → ℝ≥0}

theorem density_integrable (mv : Measurable v) (hv : ν.toMeasure = Paths.densityMeasure v) :
    Integrable (fun x => (v x:ℝ)) := by
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) ν.toMeasure := integrable_const _
  rw [hv,Paths.densityMeasure] at hi
  simpa [NNReal.smul_def,smul_eq_mul] using (integrable_withDensity_iff_integrable_smul mv).mp hi

theorem heat_trace_bound (mv : Measurable v) (hv : ν.toMeasure = Paths.densityMeasure v)
    {G : ℝ →ᵇ ℝ} (he : ∀ y, G y = gapShift (fun x => (v x:ℝ)) y)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => evolve ν t x - (v x:ℝ)) ∧
    (∫ x, ‖evolve ν t x - (v x:ℝ)‖) ≤ Mild.heat G t 0 := by
  let g (x : ℝ) := (v x:ℝ)
  have hi := translateCost_integrable ht (density_integrable mv hv)
    (NNReal.continuous_coe.measurable.comp mv)
  have heq : (fun x => evolve ν t x - g x) =ᵐ[volume]
      (fun x => ∫ y, translateCost g t (x,y)) :=
    hi.prod_right_ae.mono fun _ h => translateCost_identity mv hv ht h
  have hm := (integrable_congr heq).mpr hi.integral_prod_left
  refine ⟨hm,?_⟩
  calc
    _ ≤ ∫ x, ∫ y, ‖translateCost g t (x,y)‖ := by
      refine integral_mono_ae hm.norm hi.norm.integral_prod_left ?_
      filter_upwards [heq] with x hx
      rw [hx]
      exact norm_integral_le_integral_norm _
    _ = Mild.heat G t 0 := by
      rw [integral_integral_swap hi.norm]
      simp_rw [cost_slice, show g = (fun x => (v x:ℝ)) from rfl, ←he]
      simpa only [sub_zero,Mild.heat,zero_add,add_zero] using kernel_scaling G ht 0

theorem density_trace (mv : Measurable v) (hv : ν.toMeasure = Paths.densityMeasure v) :
    Tendsto (fun n => ∫⁻ x, ‖evolve ν (lag n) x - (v x:ℝ)‖ₑ) atTop (𝓝 0) := by
  obtain ⟨G,he,hz⟩ := gapShift_bound (density_integrable mv hv)
  have hc : Continuous (fun t : ℝ => Mild.heat G t 0) :=
    (Mild.heat_cont G).comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := (hc.tendsto 0).comp ht
  simp only [Function.comp_def,Mild.heat_zero,hz] at hh
  have hl : Tendsto (fun n => ∫ x, ‖evolve ν (lag n) x - (v x:ℝ)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (heat_trace_bound mv hv he (lag_mem n).1).2) hh
  have hr := ENNReal.tendsto_ofReal hl
  rw [ENNReal.ofReal_zero] at hr
  refine hr.congr' (Eventually.of_forall fun n => ?_)
  have hi := (heat_trace_bound mv hv he (lag_mem n).1).1
  dsimp only
  rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ENNReal.ofReal_toReal hi.hasFiniteIntegral.ne]

end Unified.Laplace30.WhiteGrid
