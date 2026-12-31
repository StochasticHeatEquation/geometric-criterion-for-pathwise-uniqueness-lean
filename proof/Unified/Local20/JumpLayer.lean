import Unified.TailLayer
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The stable clock need only have an integrable root. We integrate the
common tail envelope before taking the limit of finite-window errors. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Unified.Local20

private theorem layer_clock {a : ℝ} (ha : 1 < a) (w : ℝ≥0∞) :
    (∫⁻ t in Ioi (0:ℝ), min 1 (w^a / ENNReal.ofReal (t^a))) ≤
      ENNReal.ofReal (1+(a-1)⁻¹) * w := by
  have hp := zero_lt_one.trans ha
  have hd := sub_pos.mpr ha
  by_cases ht : w = ∞
  · rw [ht, ENNReal.mul_top (by positivity)]
    exact le_top
  by_cases hz : w = 0
  · simp [hz, ENNReal.zero_rpow_of_pos hp]
  have hw := ENNReal.toReal_pos hz ht
  have hneg : -a < -1 := neg_lt_neg ha
  have hi := integrableOn_Ioi_rpow_of_lt hneg hw
  have htail : (∫⁻ t in Ioi w.toReal, w^a / ENNReal.ofReal (t^a)) =
      ENNReal.ofReal ((a-1)⁻¹) * w := by
    calc
      _ = w^a * ∫⁻ t in Ioi w.toReal, ENNReal.ofReal (t^(-a)) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ht)]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
        have h' : 0 < t := hw.trans h
        rw [Real.rpow_neg h'.le, ENNReal.ofReal_inv_of_pos (by positivity), div_eq_mul_inv]
      _ = _ := by
        have hn : 0 ≤ᵐ[volume.restrict (Ioi w.toReal)] (fun t => t^(-a)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h using
            Real.rpow_nonneg (hw.trans h).le _
        rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Ioi_rpow_of_lt hneg hw,
          ← ENNReal.ofReal_toReal ht, ENNReal.ofReal_rpow_of_nonneg hw.le hp.le,
          ENNReal.toReal_ofReal hw.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← mul_div_assoc,mul_neg,← Real.rpow_add hw,show a + (-a + 1) = 1 by ring,
          Real.rpow_one,show -a + 1 = -(a-1) by ring,neg_div_neg_eq,div_eq_inv_mul]
  rw [← Ioc_union_Ioi_eq_Ioi hw.le, ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_one, add_mul, one_mul]
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
  · refine (lintegral_mono (fun t => min_le_left (1:ℝ≥0∞)
      (w^a / ENNReal.ofReal (t^a)))).trans_eq ?_
    rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal ht]
  · exact (lintegral_mono (fun t => min_le_right (1:ℝ≥0∞)
      (w^a / ENNReal.ofReal (t^a)))).trans_eq htail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℝ} {A : Ω → ℝ≥0∞} {C : ℝ≥0∞}

theorem jump_envelope (ha : 1 < a) (hC : C < ∞) (hm : Measurable A)
    (hi : (∫⁻ ω, A ω ^ (1/a) ∂P) < ∞) :
    (∫⁻ t in Ioi (0:ℝ), C * ∫⁻ ω, min 1 (A ω / ENNReal.ofReal (t^a)) ∂P) < ∞ := by
  have hp := zero_lt_one.trans ha
  have h : Measurable (fun z : ℝ × Ω => min 1 (A z.2 / ENNReal.ofReal (z.1^a))) :=
    measurable_const.min ((hm.comp measurable_snd).div (measurable_fst.pow_const _).ennreal_ofReal)
  rw [lintegral_const_mul' _ _ hC.ne, lintegral_lintegral_swap h.aemeasurable]
  refine ENNReal.mul_lt_top hC (lt_of_le_of_lt ?_
    (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := 1+(a-1)⁻¹)) hi))
  rw [← lintegral_const_mul _ (hm.pow_const _)]
  refine lintegral_mono fun ω => ?_
  have he := layer_clock ha (A ω ^ (1/a))
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at he
  simpa only [one_div] using he

theorem jump_layer_limit (ha : 1 < a) (hC : C < ∞) (hm : Measurable A)
    (hi : (∫⁻ ω, A ω ^ (1/a) ∂P) < ∞) {Y : ℕ → Ω → ℝ≥0∞}
    (hy : ∀ n, Measurable (Y n))
    (ht : ∀ n, ∀ t : ℝ, 0 < t → P {ω | ENNReal.ofReal t < Y n ω} ≤
      C * ∫⁻ ω, min 1 (A ω / ENNReal.ofReal (t^a)) ∂P)
    (hl : ∀ t : ℝ, 0 < t →
      Tendsto (fun n => P {ω | ENNReal.ofReal t < Y n ω}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, Y n ω ∂P) atTop (𝓝 0) := by
  simp_rw [fun n => Tail.layer_strict (P := P) (hy n)]
  rw [← lintegral_zero (μ := volume.restrict (Ioi (0:ℝ)))]
  refine tendsto_lintegral_of_dominated_convergence _ ?_ ?_
    (jump_envelope ha hC hm hi).ne ?_
  · intro n
    exact Antitone.measurable (fun _ _ h => measure_mono
      fun _ hω => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hω)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h using ht n t h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h using hl t h

end Unified.Local20

#check Unified.Local20.jump_layer_limit
#print axioms Unified.Local20.jump_envelope
#print axioms Unified.Local20.jump_layer_limit
