import Unified.Theory08.ZoomPhysical
import Unified.Gaussian
open MeasureTheory Set Filter SheTheorem
open scoped ContDiff Topology ENNReal
noncomputable section
namespace Unified.Theory08

namespace ZoomHeat

theorem abs_tail {f : ℝ → ℝ} (hf : ZoomHeatTest f) :
    Tendsto (fun x => |f x| / heatKernel 128 x) (cocompact ℝ) (𝓝 0) := by
  simpa only [abs_div,abs_of_nonneg (heatKernel_nonneg 128 _),abs_zero] using hf.2.abs

/-- Window slot when the error function already includes b^(-k-1/2). -/
def raw (b k c : ℝ) (A : Set ℝ) (x : ℝ) :=
  (b ^ (-k - 1/2))⁻¹ * ∫ y in coord b c '' A, heatKernel 1 (y-x)

theorem raw_test {A : Set ℝ} {b : ℝ} (hb : 0 < b) (k c : ℝ)
    (m : MeasurableSet A) (hA : Bornology.IsBounded A) :
    ZoomHeatTest (raw b k c A) :=
  weighted (scaled_window hb c m hA) _

theorem raw_pair (μ : FiniteMeasure ℝ) {A : Set ℝ} {b : ℝ} (hb : 0 < b) (k c : ℝ)
    (m : MeasurableSet A) (hA : Bornology.IsBounded A) :
    Gaussian.pair (state μ b k c) (raw b k c A) =
      ∫ x, (∫ y in A, heatKernel b (x-y)) ∂μ.toMeasure := by
  unfold Gaussian.pair raw
  rw [integral_const_mul,window_pair μ hb k c m hA,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hb _).ne']
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [← neg_sub x y,heatKernel_neg]

end ZoomHeat
end Unified.Theory08
