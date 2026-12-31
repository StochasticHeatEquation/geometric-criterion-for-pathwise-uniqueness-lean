import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Unified.Laplace30.HeatDifference

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Theory12 Unified.HeatStart
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.WhiteGrid
open Shift.Endpoint
set_option maxHeartbeats 1200000
variable {g : ℝ → ℝ}

/-- On an infinite space, truncate by a strictly positive integrable envelope.
This requires no domination of the masses, no random time selection, and
no integrability in the auxiliary variables. -/
theorem select_l1_rows {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsFiniteMeasure Q]
    {U : ℕ → A × ℝ → ℝ} (hm : ∀ n, Measurable (U n))
    (hl : ∀ᵐ a ∂Q, Tendsto (fun n => ∫⁻ x, ‖U n (a,x)‖ₑ) atTop (𝓝 0)) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ᵐ z ∂Q.prod volume,
      Tendsto (fun n => U (q n) z) atTop (𝓝 0) := by
  let E (n : ℕ) (z : A × ℝ) := min ‖U n z‖ (heatKernel 1 z.2)
  have he (n : ℕ) : Measurable (E n) :=
    (hm n).norm.min ((continuous_heatKernel zero_lt_one).measurable.comp measurable_snd)
  have hp (n : ℕ) (z) : 0 ≤ E n z := le_min (norm_nonneg _) (heatKernel_nonneg _ _)
  let B (n : ℕ) (a : A) := ∫⁻ x, ‖E n (a,x)‖ₑ
  have hb (n : ℕ) : Measurable (B n) := (he n).eNorm.lintegral_prod_right'
  have hi (n : ℕ) : B n ≤ᵐ[Q] (fun _ => (1:ℝ≥0∞)) := by
    refine ae_of_all _ fun a => ?_
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (heatKernel 1 x) := by
        refine lintegral_mono fun x => ?_
        rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hp _ _)]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (kernel_basic zero_lt_one).1
          (ae_of_all _ (heatKernel_nonneg 1)),(kernel_basic zero_lt_one).2,ENNReal.ofReal_one]
  have ht : ∀ᵐ a ∂Q, Tendsto (fun n => B n a) atTop (𝓝 0) := by
    filter_upwards [hl] with a ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
      (fun _ => bot_le) fun n => lintegral_mono fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hp _ _),Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hlim := tendsto_lintegral_of_dominated_convergence (μ:=Q)
    (f:=fun _ => 0) (fun _ => 1) hb hi (by simp [measure_ne_top]) ht
  rw [lintegral_zero] at hlim
  have hc : TendstoInMeasure (Q.prod volume) E atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero ?_
    exact hlim.congr' (Eventually.of_forall fun n => by
      dsimp only
      rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm (he n).aestronglyMeasurable,
        lintegral_prod _ (he n).eNorm.aemeasurable])
  obtain ⟨q,hq,hh⟩ := hc.exists_seq_tendsto_ae
  refine ⟨q,hq,?_⟩
  filter_upwards [hh] with z hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hv := hz.eventually (gt_mem_nhds (heatKernel_pos zero_lt_one z.2))
  refine hz.congr' ?_
  filter_upwards [hv] with n hn
  exact min_eq_left ((min_lt_iff.mp hn).resolve_right (lt_irrefl _)).le

end Unified.Laplace30.WhiteGrid
