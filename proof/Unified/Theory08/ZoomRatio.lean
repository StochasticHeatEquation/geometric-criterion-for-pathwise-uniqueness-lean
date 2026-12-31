import Unified.Local18.Kernel
import Unified.Local18.Survival
import Unified.Local18.SiteTest
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory Set Filter SheTheorem
open scoped ContDiff Topology ENNReal
noncomputable section
namespace Unified.Theory08

/-- The two analytic conditions used before compact truncation. -/
def ZoomHeatTest (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Tendsto (fun x => f x / heatKernel 128 x) (cocompact ℝ) (𝓝 0)

namespace ZoomHeat

theorem four_tail :
    Tendsto (fun x => heatKernel 4 x / heatKernel 128 x) (cocompact ℝ) (𝓝 0) := by
  have e := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (show (0:ℝ) < 31 / 256 by norm_num) 0
  simp only [Real.rpow_zero,one_mul] at e
  have z := e.const_mul (Real.sqrt 128)
  rw [mul_zero] at z
  refine squeeze_zero (fun x => div_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
    (fun x => ?_) z
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀
    (heatKernel_pos (by norm_num) x) (Real.exp_pos _)]
  exact Local18.penalized_kernel (by norm_num) le_rfl x le_rfl

theorem by_four {f : ℝ → ℝ} {C : ℝ} (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x, 0 ≤ f x) (he : ∀ x, f x ≤ C * heatKernel 4 x) : ZoomHeatTest f := by
  have z := four_tail.const_mul C
  rw [mul_zero] at z
  refine ⟨hf,squeeze_zero (fun x => div_nonneg (hn x) (heatKernel_nonneg _ _)) (fun x => ?_) z⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (he x) (heatKernel_nonneg _ _)

theorem smooth : ContDiff ℝ ∞ (heatKernel 1) := by
  unfold heatKernel
  simp only [ite_eq_left zero_lt_one]
  fun_prop

theorem translated (y : ℝ) : ZoomHeatTest (fun x => heatKernel 1 (y-x)) := by
  refine by_four (C := Real.sqrt 4 * Real.exp (|y| ^ 2 / 2))
    (smooth.comp (contDiff_const.sub contDiff_id)) (fun _ => heatKernel_nonneg _ _) ?_
  intro x
  rw [← neg_sub x y, heatKernel_neg]
  exact Local18.envelope_four le_rfl x

theorem window {A : Set ℝ} (m : MeasurableSet A) (b : Bornology.IsBounded A) :
    ZoomHeatTest (fun x => ∫ y in A, heatKernel 1 (y-x)) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp b
  have fin : volume A ≠ ⊤ := ((measure_mono hR).trans_lt
    (isCompact_closedBall (0:ℝ) R).measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simp [lt_top_iff_ne_top,fin]⟩
  let B := Real.sqrt 4 * Real.exp (R ^ 2 / 2)
  refine by_four (C := volume.real A * B) ?_ (fun x =>
    integral_nonneg fun _ => heatKernel_nonneg _ _) ?_
  · apply ContDiff.parametric_integral (f := fun x y : ℝ => heatKernel 1 (y-x))
      (isCompact_closedBall _ _) hR fin
    exact smooth.comp (contDiff_snd.sub contDiff_fst)
  intro x
  rw [mul_assoc,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    (integrable_const _) ?_
  filter_upwards [ae_restrict_mem m] with y hy
  rw [← neg_sub x y,heatKernel_neg]
  exact Local18.envelope_four (by simpa [Real.dist_eq] using hR hy) x

theorem site : ZoomHeatTest Local18.siteTest := by
  refine ⟨Local18.siteTest_smooth.1, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [isCompact_closedBall (0:ℝ) 2 |>.compl_mem_cocompact] with x hx
  have h : 2 < |x| := by simpa [Real.dist_eq] using hx
  rw [Local18.siteTest_off h.le,zero_div]

end ZoomHeat

theorem zoom_heat_ratio_tail :
    (∀ y : ℝ, ZoomHeatTest (fun x => heatKernel 1 (y-x))) ∧
    (∀ A : Set ℝ, MeasurableSet A → Bornology.IsBounded A →
      ZoomHeatTest (fun x => ∫ y in A, heatKernel 1 (y-x))) :=
  ⟨ZoomHeat.translated,fun _ => ZoomHeat.window⟩

end Unified.Theory08
