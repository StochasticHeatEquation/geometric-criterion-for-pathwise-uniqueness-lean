import Unified.Local16.PowerPeak
import Unified.Local16.MassBias

/-! Higher moments for the mass density, with a strictly positive gain
depending on the index and the coefficient exponent. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X Y : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ q d : ℝ}

theorem choose_power (a : Index) (hγ : 0 < γ) (hg : γ < 1) :
    ∃ q : ℝ, 1 < q ∧ q < a.val ∧ γ*q ≤ 1 := by
  obtain ⟨q,hq,hq'⟩ := exists_between (lt_min a.property.1 ((one_lt_div hγ).mpr hg))
  exact ⟨q,hq,(lt_min_iff.mp hq').1,(le_div_iff₀' hγ).mp (lt_min_iff.mp hq').2.le⟩

theorem ratio_power [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hq : 1 ≤ q) (hqa : q < a.val) (hprod : γ*q ≤ 1) (T : ℝ≥0) :
    (∫⁻ ω, peak (size (ratio X Y d)) T ω ^ q ∂P) < ∞ := by
  let C := ENNReal.ofReal (μ.mass : ℝ)
  let K := (ENNReal.ofReal d)⁻¹
  let U := peak (size (massNoise X μ)) T
  have hp := (zero_lt_one.trans_le hq).le
  have hK : K ^ q < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hp (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hd).ne')
  have hC : C ^ q < ∞ := ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofReal_ne_top
  have h₂ : (2:ℝ≥0∞)^q < ∞ := ENNReal.rpow_lt_top_of_nonneg hp (by norm_num)
  have hu : (∫⁻ ω, U ω ^ q ∂P) < ∞ :=
    regularized_power_peak ha hA hξ hγ hg hx hq hqa hprod T
  have hf : (∫⁻ ω, (2:ℝ≥0∞)^q * (U ω ^ q + C ^ q) * K ^ q ∂P) < ∞ := by
    rw [lintegral_mul_const' _ _ hK.ne,lintegral_const_mul' _ _ h₂.ne,
      lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top h₂ (ENNReal.add_lt_top.mpr ⟨hu,hC⟩)) hK
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hf
  filter_upwards [ratio_nonneg ho hd] with ω hn
  have hb : peak (size (ratio X Y d)) T ω ≤ (U ω + C) * K := by
    refine iSup_le fun t => iSup_le fun ht => ?_
    rw [size,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hn t),ratio,
      ENNReal.ofReal_div_of_pos hd,div_eq_mul_inv]
    refine mul_le_mul_left ?_ _
    have h : ‖massNoise X μ t ω‖ₑ ≤ U ω :=
      le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    rw [Real.eNorm_eq_ofReal_abs] at h
    refine le_trans ?_ (add_le_add_left h C)
    unfold C
    rw [← ENNReal.ofReal_add (abs_nonneg _) (NNReal.coe_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold massDifference massNoise
    linarith [le_abs_self (((X t ω).mass : ℝ) - (μ.mass : ℝ)),NNReal.coe_nonneg (Y t ω).mass]
  refine (ENNReal.rpow_le_rpow hb hp).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
  exact mul_le_mul_left (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp) _

end Unified.Local16
