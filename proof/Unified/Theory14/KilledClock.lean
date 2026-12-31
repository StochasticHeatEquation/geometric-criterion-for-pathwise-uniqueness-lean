import Unified.Theory14.KilledIntegral

noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed


open Unified.Theory14.Candidates

variable {D : Finset ℤ} (L : Model D)

theorem clock_integral (g : ℝ≥0 → ℝ) (T : ℝ≥0) :
    (∫ s, g s ∂dt T) = ∫ r in (0 : ℝ)..(T : ℝ), g r.toNNReal := by
  have h : (dt T).map NNReal.toReal = volume.restrict (Ioc 0 (T : ℝ)) := by
    rw [dt,Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.coe_toNNReal r hr.1.le
  rw [intervalIntegral.integral_of_le T.coe_nonneg,← h,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]
end Unified.Theory14.Killed
