import Unified.Local16.UniformClockRootBounds

/-! The global clock on the original weak equation. The only inputs are
the equation and its path data. We do not use the full moment estimate. -/
noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)

namespace Unified.Local16.Original05
open ClockRoot
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {X : Paths.Process Ω} {u v : Paths.Field Ω} {μ : FiniteMeasure ℝ} {a γ : ℝ}

/-- Same field, with the Lebesgue window and the iterated clock conventions. -/
def Global (P : Measure Ω) (a : ℝ) (v : Paths.Field Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    (∫⁻ p : ℝ × ℝ in Ioo (0:ℝ) (T:ℝ) ×ˢ univ,
      ENNReal.ofReal (|(v p.1.toNNReal ω p.2 : ℝ)| ^ a)) < ∞ ∧
    IntegrableOn (fun p : ℝ × ℝ => |(v p.1.toNNReal ω p.2 : ℝ)| ^ a)
      (Ioo (0:ℝ) (T:ℝ) ×ˢ univ) ∧
    Tail.clock a 0 T (scalar v) ω < ∞

private theorem physical (hv : Paths.PredictableField F.predictable v) (ha : 0 ≤ a)
    (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, accrued a v ω T < ∞) : Global P a v := by
  filter_upwards [hc] with ω hw T
  have hfin := hw T
  have hpow (z : ℝ × ℝ) :
      ENNReal.ofReal (|(v z.1.toNNReal ω z.2 : ℝ)| ^ a) = Clock.power v a ω z := by
    rw [abs_of_nonneg (NNReal.coe_nonneg _), ← ENNReal.ofReal_rpow_of_nonneg
      (NNReal.coe_nonneg _) ha, ENNReal.ofReal_coe_nnreal]
    rfl
  have hi : (∫⁻ p : ℝ × ℝ in strip T, ENNReal.ofReal (|(v p.1.toNNReal ω p.2 : ℝ)| ^ a)) < ∞ := by
    simp_rw [hpow]
    rwa [← strip_eq]
  have hm : Measurable (fun z => |realField v ω z|) := by
    simpa only [Real.norm_eq_abs] using (realField_meas hv ω).norm
  refine ⟨hi,⟨(hm.pow_const a).aestronglyMeasurable,?_⟩,?_⟩
  · exact (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun p => Real.rpow_nonneg (abs_nonneg _) _)).mpr hi
  · rwa [tail_clock hv]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {L : Driver P F a} {c : Scheme a} {W : WhiteNoise P F}
    {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem equation_global_clock (q : L.Equation c γ μ X u) :
    Global P a (amplitude c γ u) := by
  cases L with
  | white W =>
    change WhiteEquation W c γ μ X u at q
    apply physical (amplitude_pred c γ q.choose.predictable) (by norm_num)
    simpa only [accrued,mul_one] using Gaussian.RootPath.global_clock q
  | @marked δ D =>
    change MarkedEquation D c γ μ X u at q
    apply physical (amplitude_pred c γ q.choose.predictable) (zero_lt_one.trans δ.property.1).le
    simpa only [accrued,mul_one] using Stable.RootPath.global_clock q

/-- Even the unbundled power equations need no fixed-time density or nonzero start. -/
theorem white_power_equation (h : Gaussian.WeakSolution W γ μ X u) :
    WhiteEquation W .power γ μ X u := by
  refine ⟨h.paths,fun f hf => ?_⟩
  have he : Gaussian.integrand 1 (amplitude (.power (α:=2)) γ u) (fun z => f z.2) =
      Gaussian.integrand γ u (fun z => f z.2) := by
    ext t ω y
    simp only [Gaussian.integrand,amplitude,Real.rpow_one]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  have hw := h.equation f hf
  unfold Gaussian.WeakIdentity at hw ⊢
  dsimp only at hw ⊢
  simp only [he]
  exact hw

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem marked_power_equation (h : Stable.LocalWeakSolution D γ μ X u) :
    MarkedEquation D .power γ μ X u := by
  refine ⟨h.paths,fun f hf => ?_⟩
  have he : (fun z : Ω × Stable.Point => Stable.markField 1
      (amplitude (.power (α:=α.val)) γ u) f z.1 z.2) =
      fun z => Stable.markField γ u f z.1 z.2 := by
    ext z
    simp only [Stable.markField,amplitude,Real.rpow_one]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  unfold Stable.LocalIdentity
  rw [he]
  exact h.equation f hf

theorem white_power_clock (h : Gaussian.WeakSolution W γ μ X u) :
    Global P 2 (amplitude (.power (α:=2)) γ u) :=
  equation_global_clock (L:=.white W) (c:=.power) (X:=X) (μ:=μ) (white_power_equation h)

theorem marked_power_clock (h : Stable.LocalWeakSolution D γ μ X u) :
    Global P α.val (amplitude (.power (α:=α.val)) γ u) :=
  equation_global_clock (L:=.marked D) (c:=.power) (X:=X) (μ:=μ) (marked_power_equation h)

end Unified.Local16.Original05
