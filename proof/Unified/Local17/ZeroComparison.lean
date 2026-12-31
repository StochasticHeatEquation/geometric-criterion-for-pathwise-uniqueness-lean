import Unified.Local17.SmallPowers

/-! Comparison with zero yields a uniform small power bound.
This uses only the same ordered coupling already used for smoothing. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {k b u η C : ℝ}

theorem zero_comparison (hb : b ∈ Ioc (0:ℝ) 1) (heat : ∀ μ, heatRead K b μ)
    (he : 0 < η) (μ : State) (step : orderedStep K k b η C μ.val 0)
    (hu : u ∈ Icc (1/8:ℝ) (3/8)) {W : FM → ℝ}
    (mw : Measurable W) (nw : ∀ ν, 0 ≤ W ν) (dom : ∀ ν, W ν ≤ moment ν 128 ^ u) :
    let B := b ^ (-k) * Real.sqrt 128
    readQ K focus k b W μ.val ≤ (η*(1+B+2) + 2*(1+B+1+C)*Y μ^(1/8:ℝ)) * Y μ^u := by
  obtain ⟨p,pr,f,g,ord,G,mg,good,bad⟩ := step
  let X := fun w : FM × FM => moment w.1 128
  have nx (w) : 0 ≤ X w := tail_nonneg _ _
  obtain ⟨ix,ex⟩ := output_mean hb.1 (heat μ.val) measurable_fst f
  obtain ⟨iz,ez⟩ := output_mean hb.1 (heat 0) measurable_snd g
  rw [moment_zero,mul_zero] at ez
  have ae := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ (fun w : FM × FM => moment w.2 128) from fun w => tail_nonneg _ _) iz).mp ez
  have eq : (fun w : FM × FM => gap w.1 w.2) =ᵐ[p] X := by
    filter_upwards [ord,ae] with w o z
    change moment w.2 128 = 0 at z
    rw [gap,ordered_variation o (by norm_num : (0:ℝ)<128),z,sub_zero]
  have d : gap μ.val 0 = Y μ := by
    have ord0 : ((0:FM) : Measure ℝ) ≤ (μ.val : Measure ℝ) := fun s => zero_le
    rw [gap,ordered_variation ord0 (by norm_num : (0:ℝ)<128),moment_zero,sub_zero]
    rfl
  rw [integral_congr_ae (ae_restrict_of_ae eq),d] at good
  rw [d] at bad
  have bound : (∫ w, X w ∂p) ≤ b ^ (-k) * Real.sqrt 128 * Y μ := by
    have ht : 1+127*b ∈ Icc (1:ℝ) 128 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
    rw [mul_assoc]
    exact ex.trans_le (mul_le_mul_of_nonneg_left (wide_time ht _) (Real.rpow_nonneg hb.1.le _))
  have ia : Integrable (fun w : FM × FM => W w.1) p := by
    apply ((integrable_const (1:ℝ)).add ix).mono' (mw.comp measurable_fst).aestronglyMeasurable
    refine ae_of_all _ fun w => ?_
    change ‖W w.1‖ ≤ 1 + moment w.1 128
    rw [Real.norm_of_nonneg (nw _)]
    apply (dom w.1).trans
    have hp : 0 ≤ u := by linarith [hu.1]
    have n := tail_nonneg w.1 128
    exact (Real.rpow_le_rpow n (le_add_of_nonneg_left zero_le_one) hp).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right n)
        (by linarith [hu.2] : u ≤ 1)).trans_eq (Real.rpow_one _))
  rw [← full_read mw,act,← f,integral_map measurable_fst.aemeasurable mw.aestronglyMeasurable]
  exact small_powers (yp μ) he ia hu ix nx bound mg good bad (fun w => dom w.1)

end Unified.Local17.Physical

#check Unified.Local17.Physical.zero_comparison
#print axioms Unified.Local17.Physical.zero_comparison
