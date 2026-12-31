import Unified.Theory08.ZoomScale
import Unified.Theory08.ZoomRatio
open MeasureTheory Set Filter SheTheorem
open scoped ContDiff Topology ENNReal
noncomputable section
namespace Unified.Theory08

namespace ZoomHeat

variable {A : Set ℝ} {b : ℝ}

theorem scaled_window (hb : 0 < b) (c : ℝ) (m : MeasurableSet A)
    (hA : Bornology.IsBounded A) :
    ZoomHeatTest (fun x => ∫ y in coord b c '' A, heatKernel 1 (y-x)) :=
  zoom_heat_ratio_tail.2 _ (m.image_of_monotoneOn ((strict hb c).monotone.monotoneOn A))
    (bounded c hA)

theorem window_pair (μ : FiniteMeasure ℝ) (hb : 0 < b) (k c : ℝ)
    (m : MeasurableSet A) (hA : Bornology.IsBounded A) :
    (∫ x, (∫ y in coord b c '' A, heatKernel 1 (y-x)) ∂(state μ b k c : Measure ℝ)) =
      b ^ (-k - 1/2) * ∫ x, (∫ y in A, heatKernel b (y-x)) ∂(μ : Measure ℝ) := by
  rw [pair μ hb k c (scaled_window hb c m hA).1.continuous.measurable]
  simp_rw [fun x => change_window hb c x m]

/-- Each physical observable, including its mass normalization, is a
pairing on the same zoom state. No bound uniform as b tends to zero. -/
theorem physical (μ : FiniteMeasure ℝ) (hb : 0 < b) (k c y : ℝ)
    (m : OrdConnected A) (hA : Bornology.IsBounded A) :
    let ν := state μ b k c
    let f := fun x => heatKernel 1 (coord b c y - x)
    let g := fun x => ∫ z in coord b c '' A, heatKernel 1 (z-x)
    ZoomHeatTest f ∧ ZoomHeatTest g ∧
    (∫ x, f x ∂(ν : Measure ℝ)) = HeatStart.evolve μ b y / b ^ k ∧
    (∫ x, g x ∂(ν : Measure ℝ)) =
      b ^ (-k - 1/2) * ∫ x, (∫ z in A, heatKernel b (z-x)) ∂(μ : Measure ℝ) := by
  refine ⟨zoom_heat_ratio_tail.1 _, scaled_window hb c m.measurableSet hA, ?_,
    window_pair μ hb k c m.measurableSet hA⟩
  rw [point_pair μ hb k c y,Real.rpow_neg hb.le,div_eq_mul_inv,mul_comm]

theorem weighted {f : ℝ → ℝ} (hf : ZoomHeatTest f) (C : ℝ) :
    ZoomHeatTest (fun x => C * f x) := by
  refine ⟨contDiff_const.mul hf.1, ?_⟩
  simpa only [mul_zero,mul_div_assoc] using hf.2.const_mul C

theorem finite_tail {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} (hf : ∀ i, ZoomHeatTest (f i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in cocompact ℝ, ∀ i, |f i x| < ε * heatKernel 128 x := by
  apply eventually_all.mpr
  intro i
  filter_upwards [((hf i).2.eventually (Metric.ball_mem_nhds (0:ℝ) hε))] with x hx
  have hp : 0 < heatKernel 128 x := heatKernel_pos (by norm_num) x
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_div,abs_of_pos hp,div_lt_iff₀ hp] using hx

end ZoomHeat
end Unified.Theory08
