import Unified.Local16.EntropyConvert
import Unified.Local16.LogStop

/-! Integrate the relative clock under the terminally biased law by
projecting the likelihood at deterministic times, including event tests. -/
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {s t T : ℝ≥0} {B : Set Ω}

theorem project_relative [F.IsComplete P]
    (ha : MeasurableSet A) (hξ : 0 < ξ) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (hm : Martingale (ratio X Y d) F P) (ht : t ≤ T) (hB : MeasurableSet[F s] B) :
    let R := relative A ξ γ X Y u v
    let Q := Bias.law P (ratio X Y d) T
    (∫⁻ ω in B, ∫⁻ r in Ioc s t, ENNReal.ofReal (leftGap X Y (r,ω)) *
      powerRate a R (r,ω) ∂timeMeasure ∂P) =
        ENNReal.ofReal d * ∫⁻ ω in B, amplitudeClock a R s t ω ∂Q := by
  intro R Q
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hn := ratio_nonneg ho hd
  have hq : IsProbabilityMeasure Q := Bias.probability hm hn (ratio_initial hx hy hd he) T
  have hM : Adapted F (fun r ω => massDifference X Y ω r) :=
    fun r => (Clock.measurable_mass.comp (hx.paths.adapted r)).sub
      (Clock.measurable_mass.comp (hy.paths.adapted r))
  have hl : Measurable (leftGap X Y) :=
    ((upperLeft_pred hM).mono (SheTheorem.predictable_le_ambient F) le_rfl).ennreal_toReal
  have hf : Measurable[F.predictable] (powerRate a R) :=
    rate_predictable a (relative_driver_pred ha hx hy)
  have hf' : Measurable (powerRate a R) := hf.mono (SheTheorem.predictable_le_ambient F) le_rfl
  have hw := hl.ennreal_ofReal.mul hf'
  have h₁ := lintegral_lintegral_swap (μ := P.restrict B) (ν := timeMeasure.restrict (Ioc s t))
    (f := fun ω r => ENNReal.ofReal (leftGap X Y (r,ω)) * powerRate a R (r,ω))
    (hw.comp measurable_swap).aemeasurable
  have h₂ := lintegral_lintegral_swap (μ := Q.restrict B) (ν := timeMeasure.restrict (Ioc s t))
    (f := fun ω r => powerRate a R (r,ω)) (hf'.comp measurable_swap).aemeasurable
  refine h₁.trans (Eq.trans ?_ (congrArg (ENNReal.ofReal d * ·) h₂.symm))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  erw [set_project hm hn (hr.2.trans ht) (F.mono hr.1.le _ hB) (rate_past hf r).1,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (leftGap_fixed hξ hγ hx hy ho
    ((show (0:ℝ≥0) ≤ s from bot_le).trans_lt hr.1))] with ω he'
  rw [he',← mul_assoc,← ENNReal.ofReal_mul hd.le,ratio,mul_div_cancel₀ _ hd.ne']

end Unified.Local16
