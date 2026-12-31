import Unified.Local16.FreeMean

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {T : ℝ≥0} {k γ q C b t R M : ℝ}
  {f g : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
theorem free_norm_pow {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y P) (hq : 0 < q) :
    eLpNorm Y (ENNReal.ofReal q) P ^ q = ∫⁻ w, ‖Y w‖ₑ ^ q ∂P := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hY,
    ENNReal.toReal_ofReal hq.le,lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq]

/-- Integrate the pointwise L^q bound over a finite spatial measure. -/
theorem free_integral_norm (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hq : 1 < q)
    {V : ℝ → Ω → ℝ} {Y : Ω → ℝ} (hV : Measurable (Function.uncurry V))
    (he : Y =ᵐ[P] fun w => ∫ x, V x w ∂ρ) {B : ℝ≥0∞}
    (hB : ∀ᵐ x ∂ρ, eLpNorm (V x) (ENNReal.ofReal q) P ≤ B) :
    eLpNorm Y (ENNReal.ofReal q) P ≤ B * ρ univ := by
  have hp := zero_lt_one.trans hq
  have hY : AEStronglyMeasurable Y P :=
    (hV.stronglyMeasurable.integral_prod_left (μ := ρ)).aestronglyMeasurable.congr he.symm
  have ha : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  let D := ρ univ ^ (1-1/q)
  have hd : D^q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le
    (ENNReal.rpow_ne_top_of_nonneg ha (measure_ne_top _ _))
  rw [← ENNReal.rpow_le_rpow_iff hp,free_norm_pow hY hp]
  calc
    _ ≤ ∫⁻ w, (∫⁻ x, ‖V x w‖ₑ ^ q ∂ρ) * D^q ∂P := by
      apply lintegral_mono_ae
      filter_upwards [he] with w hw
      have hm : AEStronglyMeasurable (fun x => V x w) ρ :=
        (hV.comp (measurable_prodMk_right (y := w))).aestronglyMeasurable
      have hq' : (1:ℝ≥0∞) ≤ ENNReal.ofReal q := by
        simpa using ENNReal.ofReal_le_ofReal hq.le
      have hu := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq' hm
      rw [eLpNorm_one_eq_lintegral_eNorm hm,ENNReal.toReal_one,ENNReal.toReal_ofReal hp.le,
        div_one] at hu
      rw [hw,← free_norm_pow hm hp,← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      exact ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm _).trans hu) hp.le
    _ ≤ (B^q * ρ univ) * D^q := by
      have hm : Measurable (Function.uncurry fun x w => ‖V x w‖ₑ ^ q) := hV.eNorm.pow_const _
      rw [lintegral_mul_const' _ _ hd,← lintegral_lintegral_swap hm.aemeasurable]
      gcongr
      rw [← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [hB] with x hx
      have hv : Measurable (V x) := hV.comp (measurable_prodMk_left (x := x))
      rw [← free_norm_pow hv.aestronglyMeasurable hp]
      exact ENNReal.rpow_le_rpow hx hp.le
    _ = _ := by
      unfold D
      rw [mul_assoc,← ENNReal.rpow_mul,show (1-1/q)*q = q-1 by field_simp,
        ENNReal.mul_rpow_of_nonneg B _ hp.le]
      congr 1
      conv_lhs => lhs; rw [← ENNReal.rpow_one (ρ univ)]
      rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith),add_sub_cancel]

end Unified.Local16.Control
