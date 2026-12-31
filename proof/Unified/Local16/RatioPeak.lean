import Unified.Local16.Peak
import Unified.Local16.MassBias

/-! Dominate the running mass likelihood by the upper noise and its initial mass. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X Y : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P]

theorem ratio_peak (hA : Bornology.IsBounded A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hu : RootBound a P A ξ γ u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (T : ℝ≥0) :
    (∫⁻ ω, peak (size (ratio X Y d)) T ω ∂P) < ∞ := by
  let C := ENNReal.ofReal (μ.mass : ℝ)
  let U := peak (size (massNoise X μ)) T
  have hne := (ENNReal.ofReal_pos.mpr hd).ne'
  have hfin : (∫⁻ ω, (U ω + C) * (ENNReal.ofReal d)⁻¹ ∂P) < ∞ := by
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hne),
      lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨mass_noise_peak hA hx hu T,ENNReal.ofReal_lt_top⟩)
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hne))
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [ratio_nonneg ho hd] with ω hn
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

end Unified.Local16
