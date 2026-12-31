import Unified.Local16.ClockProject
import Unified.Local16.EntropyFinite

/-! Exact entropy balance with the relative clock under the biased law. -/
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {s t T : ℝ≥0} {B : Set Ω}

theorem entropy_balance [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hst : s ≤ t) (ht : t ≤ T) (hB : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let Q := Bias.law P (ratio X Y d) T
    let H := fun r ω => ENNReal.ofReal (entropy (massDifference X Y ω r))
    (∫⁻ ω in B, H t ω ∂P) = (∫⁻ ω in B, H s ω ∂P) +
        ENNReal.ofReal (c₁ a) * (ENNReal.ofReal d *
          ∫⁻ ω in B, amplitudeClock a R s t ω ∂Q) ∧
      (∫⁻ ω in B, amplitudeClock a R s t ω ∂Q) < ∞ := by
  intro R Q H
  have hp := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hp hγ.2 hx
  have hm := ratio_martingale hA hx hy hu (lower_root hξ hγ hx hy ho hu) d
  have hM : Adapted F (fun r ω => massDifference X Y ω r) :=
    fun r => (Clock.measurable_mass.comp (hx.paths.adapted r)).sub
      (Clock.measurable_mass.comp (hy.paths.adapted r))
  have hl : Measurable (leftGap X Y) :=
    ((upperLeft_pred hM).mono (SheTheorem.predictable_le_ambient F) le_rfl).ennreal_toReal
  let G := positiveGap A ξ γ u v
  have hi := positive_gap_equation hA hξ hp.le hγ.2.le hx hy ho
  have hf : Measurable (powerRate a G) :=
    (rate_predictable a hi.predictable).mono (SheTheorem.predictable_le_ambient F) le_rfl
  have hb : ∀ᵐ ω ∂P.restrict B, amplitudeClock a G 0 t ω < ∞ := by
    apply ae_restrict_of_ae
    filter_upwards [hi.localCost t] with ω hw
    rw [← recover_clock a hi.predictable]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (BridgeScale.C_pos a).ne').lt_top hw
  have heq : (∫⁻ ω in B, H t ω ∂P) = (∫⁻ ω in B, H s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, priceField a (leftGap X Y) G (r,ω) ∂P ∂timeMeasure :=
    entropy_generator ha hA hξ hγ hx hy ho hst hB
  have ht' : (∫⁻ ω in B, H t ω ∂P) < ∞ :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt (entropy_finite ha hA hξ hp hγ.2 hx ho t)
  rw [heq] at ht'
  rw [convert_price hl hf hb (ENNReal.add_lt_top.mp ht').2,project_relative ha hξ hγ hx hy ho hd he hm ht hB]
    at heq
  refine ⟨heq,?_⟩
  by_contra h
  rw [not_lt_top_iff.mp h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd).ne',
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (log_constants a).1).ne',add_top] at heq
  exact ht'.ne ((entropy_generator ha hA hξ hγ hx hy ho hst hB).symm.trans heq)

end Unified.Local16
