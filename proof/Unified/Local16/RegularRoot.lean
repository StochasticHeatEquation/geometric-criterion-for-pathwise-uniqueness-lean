import Unified.Local16.Energy
import Unified.Local16.TrueMass

/-! Expected clock root from the shifted equation itself. This proof
only needs a finite active volume. No uniformity in the volume is claimed. -/
open MeasureTheory Set Filter Topology SheTheorem Unified.Stable Unified.Couple
  Unified.Couple.Lip Unified.Conv
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {T : ℝ≥0}

theorem scalar_power_clock (a : Index) (ha : MeasurableSet A) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ ≤ 1) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (ω : Ω) :
    amplitudeClock a (fun w s y => shifted A ξ γ y (u s w y)) 0 T ω ^ (1/a.val) ≤
      factor (a.val * γ) A T ^ γ * eLpNorm (slice (diff u 0) ω) 2 (Clock.spaceTime T) ^ γ := by
  let H := fun s w y => shifted A ξ γ y (u s w y)
  have hp : Tail.Pred F H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) := hu
    exact (shifted_measurable ha ξ γ).comp
      (measurable_snd.prodMk (NNReal.continuous_coe.measurable.comp hm))
  have hs : (Prod.snd ⁻¹' A).indicator (slice H ω) = slice H ω := by
    funext p
    by_cases h : p.2 ∈ A
    · exact indicator_of_mem h _
    · simp [slice,H,shifted,h]
  have hf := slice_meas (show Tail.Pred F (diff u 0) from diff_pred hu (Single.zero_pred F)) ω
  have h : ∀ᵐ p ∂Clock.spaceTime T, ‖slice H ω p‖ ≤ 1 * ‖slice (diff u 0) ω p‖ ^ γ := by
    refine ae_of_all _ fun p => ?_
    simpa only [slice,H,diff,Pi.zero_apply,NNReal.coe_zero,sub_zero,Real.norm_eq_abs,
      abs_of_nonneg (NNReal.coe_nonneg (u p.1.toNNReal ω p.2)),one_mul] using
      Single.shifted_bound A hξ hγ hg p.2 (u p.1.toNNReal ω p.2)
  rw [amplitudeClock_eq (H := H)]
  simpa only [ENNReal.ofReal_one,one_mul,ENNReal.mul_rpow_of_nonneg _ _ hγ.le] using
    Single.power_clock a ha hγ hg hp T ω hs hf h

theorem regularized_root [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hV : volume A ≠ ∞) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : JumpEquation D (shifted A ξ γ) μ X u) :
    RootBound a P A ξ γ u := by
  intro T
  let R := fun ω => eLpNorm (slice (diff u 0) ω) 2 (Clock.spaceTime T)
  have he : (∫⁻ ω, R ω ∂P) < ∞ := Single.energy_finite ha hV hξ hγ hg hx T
  have hr : (∫⁻ ω, R ω ^ γ ∂P) < ∞ := by
    have h (ω) : R ω ^ γ ≤ 1 + R ω := by
      rcases le_total (R ω) 1 with h|h
      · exact (ENNReal.rpow_le_one h hγ.le).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le h hg.le).trans
          (by rw [ENNReal.rpow_one]; exact le_add_self)
    refine lt_of_le_of_lt (lintegral_mono h) ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,one_mul]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,he⟩
  have hα := zero_lt_one.trans a.property.1
  have hf := ENNReal.rpow_lt_top_of_nonneg hγ.le (factor_finite (mul_pos hα hγ)
    ((mul_le_of_le_one_right hα.le hg.le).trans a.property.2.le) (Or.inr hV) T)
  refine lt_of_le_of_lt (lintegral_mono
    (scalar_power_clock a ha hξ hγ hg.le hx.paths.predictable T)) ?_
  rw [lintegral_const_mul' _ _ hf.ne]
  exact ENNReal.mul_lt_top hf hr

end Unified.Local16
