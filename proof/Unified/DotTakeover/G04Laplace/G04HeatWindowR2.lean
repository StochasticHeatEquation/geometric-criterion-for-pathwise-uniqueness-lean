import Unified.DotTakeover.G04Laplace.G04StableTailR2
import Actual.TV
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 800000
namespace SHEClosed.Actual

/-- Explicit integrable envelope across a positive deterministic time window. -/
def heatWindowConst (r L : ℝ) := Real.sqrt (2*Real.pi*L) * (Real.sqrt (2*Real.pi*r))⁻¹

theorem heat_window_bound {r T L : ℝ} (hr : 0 < r) (hrT : r ≤ T) (hTL : T ≤ L) (z : ℝ) :
    heatKernel T z ≤ heatWindowConst r L * heatKernel L z := by
  have hT := hr.trans_le hrT
  have hL := hT.trans_le hTL
  have hs : Real.sqrt (2*Real.pi*r) ≤ Real.sqrt (2*Real.pi*T) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrT (by positivity))
  have hsinv := inv_le_inv₀ (by positivity : 0 < Real.sqrt (2*Real.pi*T))
      (by positivity : 0 < Real.sqrt (2*Real.pi*r))
  have he : -(z^2)/(2*T) ≤ -(z^2)/(2*L) := by
    rw [neg_div,neg_div]
    apply neg_le_neg
    exact div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) (by linarith)
  rw [heatKernel,ite_eq_left hT,heatKernel,ite_eq_left hL]
  calc
    _ ≤ (Real.sqrt (2*Real.pi*r))⁻¹ * Real.exp (-(z^2)/(2*L)) :=
      mul_le_mul (hsinv.mpr hs) (Real.exp_le_exp.mpr he) (by positivity) (by positivity)
    _ = _ := by
      unfold heatWindowConst
      field_simp

theorem heat_evolve_window_bound (μ : FiniteMeasure ℝ) {r T L : ℝ}
    (hr : 0 < r) (hrT : r ≤ T) (hTL : T ≤ L) (z : ℝ) :
    HeatStart.evolve μ T z ≤ heatWindowConst r L * HeatStart.evolve μ L z := by
  have hT := hr.trans_le hrT
  have hL := hT.trans_le hTL
  unfold HeatStart.evolve
  rw [← integral_const_mul]
  exact integral_mono (HeatStart.slice_integrable μ hT z)
    ((HeatStart.slice_integrable μ hL z).const_mul _) (fun x => heat_window_bound hr hrT hTL (z-x))

end SHEClosed.Actual
#print axioms SHEClosed.Actual.heat_window_bound
#print axioms SHEClosed.Actual.heat_evolve_window_bound
