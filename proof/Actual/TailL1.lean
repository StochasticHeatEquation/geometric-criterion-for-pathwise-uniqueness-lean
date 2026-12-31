import Actual.EndpointMean

open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem tail_L1 {a : ℝ} (ha : 1 < a) {B : ℝ≥0∞} (hb : B ≠ ∞) {Y : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (Y n))
    (hc : ∀ l : ℝ, 0 < l → Tendsto (fun n => P {ω | l < |Y n ω|}) atTop (𝓝 0))
    (h : ∀ n, ∀ l : ℝ, 0 < l → P {ω | l < |Y n ω|} ≤ B / ENNReal.ofReal (l^a)) :
    Tendsto (fun n => ∫⁻ ω, ‖Y n ω‖ₑ ∂P) atTop (𝓝 0) := by
  let K := B * ENNReal.ofReal ((2:ℝ)^a)
  let b (l : ℝ) := if l ≤ 1 then (1:ℝ≥0∞) else K * ENNReal.ofReal (l^(-a))
  have hbi : (∫⁻ l in Ioi (0:ℝ), b l) ≠ ∞ := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),lintegral_union measurableSet_Ioi
      (show Disjoint (Ioc (0:ℝ) 1) (Ioi 1) from disjoint_left.mpr fun _ hx hy => hx.2.not_gt hy)]
    apply ENNReal.add_ne_top.mpr
    constructor
    · rw [show (∫⁻ l in Ioc (0:ℝ) 1, b l) = ∫⁻ _ in Ioc (0:ℝ) 1, (1:ℝ≥0∞) from
        setLIntegral_congr_fun measurableSet_Ioc fun l hl => ite_eq_left hl.2]
      simp
    · have hk := ENNReal.mul_ne_top hb (ENNReal.ofReal_ne_top (r:=((2:ℝ)^a)))
      rw [show (∫⁻ l in Ioi (1:ℝ), b l) = ∫⁻ l in Ioi (1:ℝ), K * ENNReal.ofReal (l^(-a)) from
        setLIntegral_congr_fun measurableSet_Ioi fun l hl => ite_eq_right (not_le.mpr hl),
        lintegral_const_mul' _ _ hk]
      exact ENNReal.mul_ne_top hk
        (ne_top_of_le_ne_top (integrableOn_Ioi_rpow_of_lt (neg_lt_neg ha) (by norm_num : (0:ℝ) < 1)).hasFiniteIntegral.ne (lintegral_mono fun _ => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)))
  let A (n : ℕ) (l : ℝ) := P {ω | ENNReal.ofReal l ≤ ‖Y n ω‖ₑ}
  have had (n : ℕ) : Antitone (A n) := fun _ _ h => measure_mono fun _ hw =>
    (ENNReal.ofReal_le_ofReal h).trans hw
  have hle (n : ℕ) (l : ℝ) (hl : 0 < l) : A n l ≤ P {ω | l/2 < |Y n ω|} := by
    apply measure_mono
    intro ω hw
    rw [mem_ofPred,Real.eNorm_eq_ofReal_abs] at hw
    exact lt_of_lt_of_le (half_lt_self hl) ((ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hw)
  have ht : Tendsto (fun n => ∫⁻ l in Ioi (0:ℝ), A n l) atTop
      (𝓝 (∫⁻ _ in Ioi (0:ℝ), (0:ℝ≥0∞))) := by
    apply tendsto_lintegral_of_dominated_convergence b (fun n => (had n).measurable) _ hbi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc _ (half_pos hl))
        (fun _ => zero_le) (fun n => hle n l hl)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
      dsimp only [b]
      split
      · exact prob_le_one
      · apply (hle n l hl).trans
        apply (h n _ (half_pos hl)).trans
        have hl' := mem_Ioi.mp hl
        rw [Real.div_rpow hl'.le (by norm_num),ENNReal.ofReal_div_of_pos (by positivity),
          Real.rpow_neg hl'.le,ENNReal.ofReal_inv_of_pos (by positivity),div_eq_mul_inv,
          ENNReal.inv_div]
        · simp only [K,div_eq_mul_inv,mul_assoc,le_refl]
        · exact Or.inl ENNReal.ofReal_ne_top
        · exact Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [lintegral_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n =>
    (lintegral_eq_lintegral_measure_ofReal_le P (hm n).eNorm.aemeasurable).symm)
end SHEClosed.Actual
