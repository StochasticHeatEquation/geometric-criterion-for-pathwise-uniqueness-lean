import Unified.LipClock
import Mathlib.Analysis.MeanInequalitiesPow

/-! On a bounded active set the clock root of a sublinear field is bounded by
a sublinear power of the L² norm. The support constant can depend on A. -/
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem Unified.Stable Unified.Couple
  Unified.Couple.Lip Unified.Conv
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Single

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {u : Paths.Field Ω} {A : Set ℝ} {ξ γ : ℝ} {T : ℝ≥0} {τ : Ω → WithTop ℝ≥0}

theorem power_clock {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (a : Index) (ha : MeasurableSet A) (hγ : 0 < γ) (hg : γ ≤ 1)
    {H : ℝ≥0 → Ω → ℝ → E} (hp : Tail.Pred F H) (T : ℝ≥0) (ω : Ω)
    (hs : (Prod.snd ⁻¹' A).indicator (slice H ω) = slice H ω)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ᵐ p ∂Clock.spaceTime T, ‖slice H ω p‖ ≤ C * ‖f p‖ ^ γ) :
    Tail.clock a.val 0 T H ω ^ (1/a.val) ≤
      ENNReal.ofReal C * (factor (a.val * γ) A T *
        eLpNorm f 2 (Clock.spaceTime T)) ^ γ := by
  let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' A
  let ν := Clock.spaceTime T
  have hB : MeasurableSet B := measurable_snd ha
  have hZ : Measurable (slice H ω) := slice_meas hp ω
  have hα := zero_lt_one.trans a.property.1
  have hj := mul_pos hα hγ
  have hj' := (mul_le_of_le_one_right hα.le hg).trans a.property.2.le
  have hpq : ENNReal.ofReal (a.val * γ) ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal hj'
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (μ := ν.restrict B) (f := f) hpq (ENNReal.ofReal_pos.mpr hj)
  rw [Measure.restrict_apply_univ,ENNReal.toReal_ofReal hj.le,ENNReal.toReal_ofNat,
    mul_comm (eLpNorm f 2 (ν.restrict B))] at hle
  have hr : eLpNorm (slice H ω) (ENNReal.ofReal a.val) ν =
      eLpNorm (slice H ω) (ENNReal.ofReal a.val) (ν.restrict B) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet,hs]
  have hn : Tail.clock a.val 0 T H ω ^ (1/a.val) = eLpNorm (slice H ω) (ENNReal.ofReal a.val) ν := by
    unfold ν
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα).ne'
      ENNReal.ofReal_ne_top hZ.aestronglyMeasurable, ENNReal.toReal_ofReal hα.le,
      Clock.spaceTime,lintegral_prod _ (hZ.eNorm.pow_const _).aemeasurable]
    rfl
  rw [hn,hr]
  have hb : ∀ᵐ p ∂ν.restrict B, ‖slice H ω p‖ ≤ C * ‖‖f p‖ ^ γ‖ := by
    filter_upwards [ae_restrict_of_ae h] with p hh
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hh
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hZ.aestronglyMeasurable hb _).trans ?_
  rw [eLpNorm_norm_rpow f hf.aestronglyMeasurable hγ,← ENNReal.ofReal_mul hα.le]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (hle.trans
    (mul_le_mul_right (eLpNorm_mono_measure f Measure.restrict_le_self) _)) hγ.le) _

theorem shifted_bound (A : Set ℝ) (hξ : 0 < ξ) (hγ : 0 < γ) (hg : γ ≤ 1)
    (y : ℝ) (r : ℝ≥0) : |shifted A ξ γ y r| ≤ (r : ℝ) ^ γ := by
  by_cases hy : y ∈ A
  · rw [shifted,indicator_of_mem hy,max_eq_right (NNReal.coe_nonneg r),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hξ.le
        (le_add_of_nonneg_left (NNReal.coe_nonneg r)) hγ.le))]
    exact sub_le_iff_le_add.mpr (Real.rpow_add_le_add_rpow (NNReal.coe_nonneg r) hξ.le hγ.le hg)
  · rw [shifted,indicator_of_notMem hy,abs_zero]
    exact Real.rpow_nonneg (NNReal.coe_nonneg r) _

omit m in
theorem convolution_point (hA : MeasurableSet A) (hξ : 0 < ξ) (hγ : 0 < γ) (hg : γ ≤ 1)
    {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖Lip.driver (shifted A ξ γ) T τ u 0 s ω y‖ ≤
      heatNorm T * ‖stopField τ (diff u 0) s ω y‖ ^ γ := by
  have hb := shifted_coeff hA hξ hγ.le hg
  have hx := atom_le y (show 0 ≤ s from bot_le) (le_of_eq (zero_add T).symm)
  by_cases h : (s : WithTop ℝ≥0) ≤ τ ω
  · have hz : shifted A ξ γ y 0 = 0 := by simp [shifted]
    simp only [Lip.driver,ite_eq_left h,kernel_sub hb,stopField,ite_eq_left (And.intro hs h),
      diff,Real.norm_eq_abs,norm_smul,Pi.zero_apply,NNReal.coe_zero,hz,sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg (u s ω y))]
    rw [mul_comm]
    exact mul_le_mul hx (shifted_bound A hξ hγ hg _ _) (abs_nonneg _)
      ((norm_nonneg _).trans hx)
  · simp only [Lip.driver,ite_eq_right h,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans hx) (Real.rpow_nonneg (norm_nonneg _) _)

end Unified.Local16.Single
