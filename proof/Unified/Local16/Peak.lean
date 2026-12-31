import Unified.Local16.TrueMass
import Unified.TailTransfer

/-! An integrable running maximum for the actual mass process. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {H : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ} [F.IsComplete P]

theorem root_peak (hi : Compensated D (driver H) I) (T : ℝ≥0)
    (hc : (∫⁻ ω, amplitudeClock a H 0 T ω ^ (1/a.val) ∂P) < ∞) :
    (∫⁻ ω, peak (size I) T ω ∂P) < ∞ := by
  let J := D.integral hi.localCost hi.predictable
  have hj : IsIntegral D (fun ω p => driver H (ω,p)) J :=
    D.integral_spec hi.localCost hi.predictable
  have he : peak (size I) T =ᵐ[P] peak (size J) T := by
    filter_upwards [hi.isIntegral.unique hj] with ω hw
    simp only [peak,size,hw]
  have hm : Measurable (peak (size J) T) := peak_meas_cadlag
    (D.integral_adapted hi.localCost hi.predictable)
    (D.integral_cadlag hi.localCost hi.predictable) T
  rw [lintegral_congr_ae he,layer_strict hm]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (layerBound_finite (clock_meas a hi.predictable T) hc)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
  refine le_trans ?_ (uniform_error_tail hj hi.predictable hi.predictable (fun _ => le_rfl) T hl)
  apply measure_mono
  intro ω h
  change ENNReal.ofReal l < ⨆ t ≤ T, size J t ω at h
  obtain ⟨t,ht⟩ := lt_iSup_iff.mp h
  obtain ⟨ht',hv⟩ := lt_iSup_iff.mp ht
  refine ⟨t,ht',?_⟩
  rw [size,Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt hl)] at hv
  exact hv

theorem mass_noise_peak {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
    {A : Set ℝ} {ξ γ : ℝ} (hA : Bornology.IsBounded A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hu : RootBound a P A ξ γ u) (T : ℝ≥0) :
    (∫⁻ ω, peak (size (massNoise X μ)) T ω ∂P) < ∞ := by
  have hg : driver (fun w s y => shifted A ξ γ y (u s w y)) =
      markTest (shifted A ξ γ) u (fun _ => 1) := by
    funext z
    simp only [driver,markTest,testField,one_mul]
  refine root_peak (H := fun w s y => shifted A ξ γ y (u s w y)) (D := D) ?_ T (hu T)
  rw [hg]
  exact constant_equation hA hx

end Unified.Local16
