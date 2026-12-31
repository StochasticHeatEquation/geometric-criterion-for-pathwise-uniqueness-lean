import Unified.FlowMeasurable
import Unified.Duhamel

/-! Order, bounded convergence and linearity for the absorption iteration. -/
noncomputable section
open MeasureTheory SheTheorem Filter Set
open scoped Topology
namespace Unified.Absorption

variable {C t : ℝ} {b d : ℝ → ℝ → ℝ}

theorem damp_mono (hC : 0 ≤ C) (hb : Strip b) (hd : Strip d)
    (h : ∀ r, 0 < r → ∀ y, b r y ≤ d r y) (t x : ℝ) :
    damp C b t x ≤ damp C d t x := by
  refine integral_mono_ae (hb.weighted hC t x) (hd.weighted hC t x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact integral_mono (hb.space t x r hr) (hd.space t x r hr)
    (fun y ↦ mul_le_mul_of_nonneg_left (h r hr.1 y) (heatKernel_nonneg _ _))

theorem smooth_limit {u : ℕ → ℝ → ℝ → ℝ} (hu : ∀ n, Strip (u n))
    {B r : ℝ} (hr : r ∈ Ioo 0 t) (hB : ∀ n y, ‖u n r y‖ ≤ B)
    (hl : ∀ y, Tendsto (fun n ↦ u n r y) atTop (𝓝 (b r y))) (x : ℝ) :
    Tendsto (fun n ↦ smoothed (u n) t x r) atTop (𝓝 (smoothed b t x r)) := by
  unfold smoothed
  refine tendsto_integral_of_dominated_convergence (fun y ↦ heatKernel (t-r) (x-y) * B)
    (fun n ↦ ((hu n).space t x r hr).aestronglyMeasurable)
    ((integrable_heatKernel_sub (sub_pos.mpr hr.2) x).mul_const B) ?_ ?_
  · intro n
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hB n y) (heatKernel_nonneg _ _)
  · filter_upwards with y using tendsto_const_nhds.mul (hl y)

theorem damp_limit (hC : 0 ≤ C) {u : ℕ → ℝ → ℝ → ℝ} (hu : ∀ n, Strip (u n))
    {B : ℝ} (hB : ∀ n, ∀ r ∈ Ioo 0 t, ∀ y, ‖u n r y‖ ≤ B)
    (hl : ∀ r, 0 < r → ∀ y, Tendsto (fun n ↦ u n r y) atTop (𝓝 (b r y))) (x : ℝ) :
    Tendsto (fun n ↦ damp C (u n) t x) atTop (𝓝 (damp C b t x)) := by
  unfold damp
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun n ↦ ((hu n).weighted hC t x).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (sub_nonneg.mpr hr.2.le)))).trans
        ((hu n).smooth_bound t x r hr (hB n r hr))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact tendsto_const_nhds.mul (smooth_limit hu hr (fun n ↦ hB n r hr) (hl r hr.1) x)

theorem loss_combo (hb : Strip b) (hd : Strip d) (C c t x : ℝ) :
    loss (fun r y ↦ C * b r y + c * d r y) t x = C * loss b t x + c * loss d t x := by
  unfold loss
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (Integrable.const_mul (hb.time t x) C) (Integrable.const_mul (hd.time t x) c)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  unfold smoothed
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hb.space t x r hr).const_mul C) ((hd.space t x r hr).const_mul c)]
  apply integral_congr_ae
  filter_upwards with y
  ring

end Unified.Absorption
