import Unified.ResolveTilt
import Unified.Duhamel

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve

theorem Probe.flow_comp (f : Probe) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (x : ℝ) :
    Mild.heat (f.flow r).f s x = (f.flow (s+r)).f x := by
  rcases hs.eq_or_lt with h|h
  · simp [← h]
  rw [(f.flow r).smooth_def h,f.flow_apply (add_nonneg hs hr.le),
    f.smooth_def (add_pos h hr)]
  simp_rw [f.flow_apply hr.le, f.smooth_def hr]
  exact Absorption.smooth_semigroup h hr f.f.continuous.measurable f.f.norm_coe_le_norm x

theorem Probe.flow_heat (f : Probe) {r : ℝ} {T : ℝ≥0} (hr : (T:ℝ) < r) :
    Mild.heat (f.flow (r-T)).f T = (f.flow r).f := by
  ext x
  rw [f.flow_comp (sub_pos.mpr hr) T.coe_nonneg,add_sub_cancel]

theorem Probe.flow_backward (f : Probe) {r : ℝ} {T : ℝ≥0} (hr : (T:ℝ) < r) :
    Mild.backward T T (f.flow (r-T)).f = Mild.onTime T (fun s => (f.flow (r-s)).f) := by
  ext z
  by_cases hz : z.1 ∈ Ioc 0 T
  · simp only [Mild.backward,Mild.onTime,indicator_of_mem hz]
    rw [f.flow_comp (sub_pos.mpr hr) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.2)),
      show (T:ℝ)-z.1+(r-T) = r-z.1 by ring]
  · simp [Mild.backward,Mild.onTime,hz]

end Unified.Resolve
