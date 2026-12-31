import Unified.LipActual

/-! Use the zero convolution against a single nonzero deterministic start. -/
open MeasureTheory Set Filter Topology SheTheorem Unified.Stable Unified.Couple
  Unified.Couple.Lip Unified.Conv
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Single

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {T : ℝ≥0} {τ : Ω → WithTop ℝ≥0}

omit m in
theorem zero_kernel (A : Set ℝ) (ξ γ : ℝ) (T : ℝ≥0) :
    kernel (shifted A ξ γ) T (0 : Paths.Field Ω) = 0 := by
  funext s ω y
  by_cases hy : y ∈ A <;> simp [kernel,Conv.integrand,amp,shifted,hy]

theorem zero_jump [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM a P F) (T : ℝ≥0) :
    Tail.Jump basis D 0 0 T univ (fun _ _ => 0) := by
  refine ⟨fun _ => measurable_const,fun _ => continuous_const.isCadlag,fun i => ?_⟩
  convert Compensated.zero D using 1
  · funext z
    simp [markedSlice,Tail.component,indicator]
  · funext s ω
    simp

theorem zero_pred (F : Filtration ℝ≥0 m) :
    Paths.PredictableField F.predictable (0 : Paths.Field Ω) := measurable_const

omit [IsProbabilityMeasure P] in
theorem stopped_le {M L : ℝ≥0 → Ω → Space} (hτ : IsStoppingTime F τ)
    (hp : PredictableField F (diff u 0))
    (hu : ∀ᵐ ω ∂P, Represents T μ u M ω)
    (h : ∀ t : ℝ≥0, t ≤ T → ∀ x : Space, Earlier T t x →
      ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
        inner ℝ x (M T ω) - inner ℝ x (0 : Space) = inner ℝ x (L T ω))
    (hz : ∀ᵐ ω ∂P, ∀ s ≤ (0:ℝ≥0), L s ω = 0) :
    ∀ᵐ ω ∂P, error τ u 0 T ω ≤ ‖init T μ‖ₑ + Tail.maximum 0 T L ω := by
  have hs := before_support (N := fun _ _ => (0:Space)) h
  filter_upwards [hu,hs,hz] with ω hw hω h₀
  have hadd : (init T μ + L T ω : Space) =ᵐ[Clock.spaceTime T]
      (⇑(init T μ) + ⇑(L T ω)) := by
    rw [spaceTime_eq]
    exact ae_restrict_of_ae (Lp.coeFn_add _ _)
  have hzero : (⇑(0:Space)) =ᵐ[Clock.spaceTime T] 0 := by
    rw [spaceTime_eq]
    exact ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ)))
  calc
    _ ≤ eLpNorm (init T μ + L T ω : Space) 2 (Clock.spaceTime T) := by
      apply eLpNorm_mono_ae (slice_meas (show Tail.Pred F (stopField τ (diff u 0))
        from hp.stopField hτ) ω).aestronglyMeasurable
      filter_upwards [hw.2.2,hω,hadd,hzero,init_ae T μ] with p he hL hsum hz' hμ
      simp only [slice,stopField]
      split
      · next hpt =>
        have ha : (M T ω) p = (L T ω) p := by
          simpa only [hz',Pi.zero_apply,sub_zero] using hL hpt.2
        simp only [diff,Pi.zero_apply,NNReal.coe_zero,sub_zero,he,ha,hsum,Pi.add_apply,hμ,le_refl]
      · rw [norm_zero]
        exact norm_nonneg _
    _ ≤ ‖init T μ + L T ω‖ₑ := by
      rw [Lp.eNorm_def]
      exact eLpNorm_mono_measure _ (by rw [spaceTime_eq]; exact Measure.restrict_le_self)
    _ ≤ ‖init T μ‖ₑ + ‖L T ω‖ₑ := eNorm_add_le _ _
    _ ≤ _ := by
      apply add_le_add_right
      refine le_iSup₂_of_le (T:ℝ) (show (T:ℝ) ∈ Icc ((0:ℝ≥0):ℝ) T from
        ⟨T.val_nonneg,le_rfl⟩) ?_
      rw [Real.toNNReal_coe,h₀ 0 le_rfl,sub_zero]

def stableK (a : Index) :=
  ENNReal.ofReal (Tail.stableConst (finiteConstant a).toReal a.val 1)

theorem single_estimate [F.IsComplete P] [F.IsRightContinuous]
    (hb : Coefficient (shifted A ξ γ) A (γ * ξ ^ (γ - 1)))
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hτ : IsStoppingTime F τ)
    (hf : ∀ᵐ ω ∂P, Tail.clock a.val 0 T (Lip.driver (shifted A ξ γ) T τ u 0) ω ≠ ∞) :
    (∫⁻ ω, error τ u 0 T ω ∂P) ≤ ‖init T μ‖ₑ +
      stableK a * ∫⁻ ω, Tail.clock a.val 0 T (Lip.driver (shifted A ξ γ) T τ u 0) ω ^ (1/a.val) ∂P := by
  obtain ⟨M,hM,hu⟩ := hx.mild hb.meas hb.nonneg T
  have hp := driver_pred hτ hb hx.paths.predictable (zero_pred F) T
  obtain ⟨L,hL⟩ := Tail.jump_exists basis D hp MeasurableSet.univ hf
  have hN : Tail.Jump basis D (kernel (shifted A ξ γ) T (0 : Paths.Field Ω))
      0 T univ (fun _ _ => 0) := by rw [zero_kernel]; exact zero_jump D T
  have hK : ∀ᵐ ω ∂P, Tail.clock a.val 0 T (kernel (shifted A ξ γ) T (0 : Paths.Field Ω)) ω ≠ ∞ := by
    rw [zero_kernel]
    simp [Tail.clock,ENNReal.zero_rpow_of_pos (zero_lt_one.trans a.property.1)]
  have he := stopped_le hτ (diff_pred hx.paths.predictable (zero_pred F)) hu
    (fun t _ x hx' => jump_before hτ
      (integrand_pred (amp_pred hb.meas hx.paths.predictable) T 1)
      (integrand_pred (amp_pred hb.meas (zero_pred F)) T 1) hp
      (hx.conv_clock hb.meas hb.nonneg T) hK hf
      hM hN hL x (driver_inner _ T τ u 0 x) (kernel_late _ u 0 hx')) hL.zero
  refine (lintegral_mono_ae he).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  apply add_le_add_right
  simpa only [stableK,Measure.restrict_univ,ENNReal.rpow_one] using
    hL.moment hp MeasurableSet.univ (G := univ) MeasurableSet.univ (q := 1) le_rfl a.property.1

end Unified.Local16.Single
