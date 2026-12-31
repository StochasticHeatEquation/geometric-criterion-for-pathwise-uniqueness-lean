import Unified.Local16.RegularRoot
import Unified.Local16.Peak

/-! Higher moments for the mass martingale at each fixed regularization.
The estimate includes the endpoint qγ = 1 when q < α. -/
open MeasureTheory Set Filter Topology SheTheorem Unified.Stable Unified.Couple
  Unified.Couple.Lip Unified.Conv Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ q : ℝ} {H : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}

theorem power_peak [F.IsComplete P] (hi : Compensated D (driver H) I)
    (hq : 1 ≤ q) (hqa : q < a.val) (T : ℝ≥0)
    (hc : (∫⁻ ω, amplitudeClock a H 0 T ω ^ (q/a.val) ∂P) < ∞) :
    (∫⁻ ω, peak (size I) T ω ^ q ∂P) < ∞ := by
  let J := D.integral hi.localCost hi.predictable
  have hj : IsIntegral D (fun ω p => driver H (ω,p)) J :=
    D.integral_spec hi.localCost hi.predictable
  have he : (fun ω => peak (size I) T ω ^ q) =ᵐ[P] fun ω => peak (size J) T ω ^ q := by
    filter_upwards [hi.isIntegral.unique hj] with ω hw
    simp only [peak,size,hw]
  have hm : Measurable (peak (size J) T) := peak_meas_cadlag
    (D.integral_adapted hi.localCost hi.predictable)
    (D.integral_cadlag hi.localCost hi.predictable) T
  rw [lintegral_congr_ae he]
  refine lt_of_le_of_lt (stable_tail (C := (maximalConstant a).toReal) hq hqa hm
    (clock_meas a hi.predictable T) ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc)
  intro l hl
  rw [ENNReal.ofReal_toReal (maximalConstant_finite a).ne]
  refine le_trans ?_ (uniform_error_tail hj hi.predictable hi.predictable (fun _ => le_rfl) T hl)
  apply measure_mono
  intro ω h
  change ENNReal.ofReal l < ⨆ t ≤ T, size J t ω at h
  obtain ⟨t,ht⟩ := lt_iSup_iff.mp h
  obtain ⟨ht',hv⟩ := lt_iSup_iff.mp ht
  refine ⟨t,ht',?_⟩
  rw [size,Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le] at hv
  exact hv

theorem regularized_power_peak [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hq : 1 ≤ q) (hqa : q < a.val) (hprod : γ * q ≤ 1) (T : ℝ≥0) :
    (∫⁻ ω, peak (size (massNoise X μ)) T ω ^ q ∂P) < ∞ := by
  let G := fun w s y => shifted A ξ γ y (u s w y)
  have hi : Compensated D (driver G) (massNoise X μ) := by
    have he : driver G = markTest (shifted A ξ γ) u (fun _ => 1) := by
      funext z
      simp only [driver,G,markTest,testField,one_mul]
    rw [he]
    exact constant_equation hA hx
  apply power_peak hi hq hqa
  let R := fun ω => eLpNorm (slice (diff u 0) ω) 2 (Clock.spaceTime T)
  let K := factor (a.val * γ) A T
  have hV := (hA.measure_lt_top (μ := volume)).ne
  have hα := zero_lt_one.trans a.property.1
  have hq' := zero_lt_one.trans_le hq
  have hp := mul_pos hγ hq'
  have hf : K ^ (γ*q) < ∞ := ENNReal.rpow_lt_top_of_nonneg hp.le (factor_finite (mul_pos hα hγ)
    ((mul_le_of_le_one_right hα.le hg.le).trans a.property.2.le) (Or.inr hV) T)
  have he : (∫⁻ ω, R ω ∂P) < ∞ := Single.energy_finite ha hV hξ hγ hg hx T
  have h (ω) : amplitudeClock a G 0 T ω ^ (q/a.val) ≤ K ^ (γ*q) * (1 + R ω) := by
    have hu := ENNReal.rpow_le_rpow (scalar_power_clock a ha hξ hγ hg.le hx.paths.predictable T ω)
      hq'.le
    rw [← ENNReal.rpow_mul,show 1/a.val*q = q/a.val by ring,
      ENNReal.mul_rpow_of_nonneg _ _ hq'.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul] at hu
    refine hu.trans (mul_le_mul_right (show R ω ^ (γ*q) ≤ 1 + R ω from ?_) _)
    rcases le_total (R ω) 1 with h|h
    · exact (ENNReal.rpow_le_one h hp.le).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h hprod).trans
        (by rw [ENNReal.rpow_one]; exact le_add_self)
  refine lt_of_le_of_lt (lintegral_mono h) ?_
  rw [lintegral_const_mul' _ _ hf.ne,lintegral_add_left measurable_const,
    lintegral_const,measure_univ,one_mul]
  exact ENNReal.mul_lt_top hf (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,he⟩)

end Unified.Local16
