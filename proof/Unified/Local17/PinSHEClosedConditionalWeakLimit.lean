/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/WeakLimit.lean. -/
module
public import Unified.Local17.PinSHEClosedConditionalAveragedIdentity
public import Unified.Local17.PinSHEClosedConditionalPathRecovery

@[expose] public section
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace G17Closed.Conditional
noncomputable section

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace (E × ℝ)]


def pairing (read : E → ℝ≥0 → ℝ → ℝ≥0) (f : ℝ →ᵇ ℝ) (e : E) (t : ℝ) :=
  ∫ y, (read e t.toNNReal y : ℝ) * f y

/-- For a fixed smooth test and its second derivative, or one and zero. -/
theorem weak_limit_test
    (X : ∀ n, Ω n → E) (Z : Ω' → E) (read : E → ℝ≥0 → ℝ → ℝ≥0)
    (μ : FiniteMeasure ℝ) (f g : ℝ →ᵇ ℝ) (Y : ℝ≥0 → Ω' → FiniteMeasure ℝ)
    (Mn : ∀ n, Ω n → ℝ → ℝ) (M : ℝ≥0 → Ω' → ℝ)
    (Jn : ∀ n, ℚ → Ω n → ℝ) (J : ℚ → Ω' → ℝ)
    {mn : ℕ → ℝ} (hm : Tendsto mn atTop (𝓝 (∫ y, f y ∂μ)))
    (hpre : ∀ n, ∀ᵐ ω ∂P n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      pairing read f (X n ω) t = mn n + (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, pairing read g (X n ω) s) + Mn n ω t)
    (hc : ∀ q : ℚ, 0 < (q : ℝ) →
      Continuous (fun e => ∫ t in (0 : ℝ)..q, driftResidual (pairing read f) (pairing read g) e t))
    (hi : ∀ᵐ ω ∂Q, ∀ N : ℕ, IntervalIntegrable (driftResidual (pairing read f) (pairing read g) (Z ω)) volume 0 N)
    (hn : ∀ n, TimeIBP (P n) (Mn n) (Jn n)) (hb : TimeIBP Q (fun ω t => M t.toNNReal ω) J)
    (hl : RampLaws P Q X Z Jn J)
    (hY : ∀ᵐ ω ∂Q, IsCadlag (fun t => Y t ω))
    (hM : ∀ᵐ ω ∂Q, IsRightContinuous (fun t => M t ω))
    (hv : ∀ᵐ p ∂Q.prod (volume.restrict (Ioi (0 : ℝ))), Measurable (read (Z p.1) p.2.toNNReal))
    (hD : ∀ᵐ p ∂Q.prod (volume.restrict (Ioi (0 : ℝ))),
      (Y p.2.toNNReal p.1 : Measure ℝ) =
        volume.withDensity (fun y => (read (Z p.1) p.2.toNNReal y : ℝ≥0∞)))
    :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, (∫ y, f y ∂(Y t ω)) =
      (∫ y, f y ∂μ) + 1/2 * (∫ s in Ioc (0 : ℝ) t, ∫ y, g y ∂(Y s.toNNReal ω)) + M t ω := by
  apply recovered_weak_test_ae Q μ Y (fun t ω => read (Z ω) t) f g M hY hM hv hD
  have h := averaged_identity X Z (pairing read f) (pairing read g) Mn
    (fun ω t => M t.toNNReal ω) Jn J hm hpre hc hi hn hb hl
  filter_upwards [h] with ω hω
  filter_upwards [hω, ae_restrict_mem measurableSet_Ioi] with t ht ht'
  rw [intervalIntegral.integral_of_le (le_of_lt ht')] at ht
  exact ht

end
end G17Closed.Conditional
