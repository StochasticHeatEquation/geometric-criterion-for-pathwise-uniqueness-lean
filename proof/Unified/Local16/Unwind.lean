import Unified.Local16.CumMeas

/-! Restore an absolutely continuous positive factor in the conditional
mean of a nonnegative martingale. All calculations precede cancellation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ}
  {s t : ℝ≥0} {f : ℝ≥0 × Ω → ℝ≥0∞} {c : ℝ} {B : Set Ω}

theorem set_project (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω)
    (hst : s ≤ t) (hB : MeasurableSet[F s] B) {g : Ω → ℝ≥0∞} (hg : Measurable[F s] g) :
    (∫⁻ ω in B, g ω ∂Bias.law P Z t) = ∫⁻ ω in B, ENNReal.ofReal (Z s ω) * g ω ∂P := by
  have hb := F.le s _ hB
  rw [← lintegral_indicator hb,Bias.project hm hn hst (hg.indicator hB),← lintegral_indicator hb]
  apply lintegral_congr
  intro ω
  by_cases h : ω ∈ B <;> simp [h]

theorem unwind (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω)
    (h₀ : ∀ᵐ ω ∂P, Z 0 ω = 1) (hst : s ≤ t) (hB : MeasurableSet[F s] B)
    (hf : Measurable[F.predictable] f) (hc : 0 ≤ c)
    (hfin : ∀ᵐ ω ∂P, cum (fun r => f (r,ω)) t < ∞) :
    let U := fun r ω => ENNReal.ofReal (Z r ω) * clockE f c (r,ω)
    (∫⁻ ω in B, U t ω ∂P) = (∫⁻ ω in B, U s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, U r ω * ENNReal.ofReal (c * (f (r,ω)).toReal) ∂P ∂timeMeasure := by
  intro U
  let Q := Bias.law P Z t
  have hq : IsProbabilityMeasure Q := Bias.probability hm hn h₀ t
  have ha : Q ≪ P := withDensity_absolutelyContinuous _ _
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hf' : Measurable f := hf.mono (SheTheorem.predictable_le_ambient F) le_rfl
  obtain ⟨he,had⟩ := clockE_meas hf c
  let H := fun z => clockE f c z * ENNReal.ofReal (c * (f z).toReal)
  have hh : Measurable H := he.mul (measurable_const.mul hf'.ennreal_toReal).ennreal_ofReal
  have h (r) (hs : s ≤ r) (ht : r ≤ t) :
      (∫⁻ ω in B, clockE f c (r,ω) ∂Q) = ∫⁻ ω in B, U r ω ∂P :=
    set_project hm hn ht (F.mono hs _ hB) (had r)
  rw [← h t hst le_rfl,← h s le_rfl hst]
  calc
    _ = ∫⁻ ω in B, clockE f c (s,ω) + ∫⁻ r in Ioc s t, H (r,ω) ∂timeMeasure ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (hfin.filter_mono ha.ae_le)] with ω hw
      exact cum_expand hst (hf'.comp (measurable_prodMk_right (y := ω))) hw hc
    _ = _ := by
      rw [lintegral_add_left ((had s).mono (F.le s) le_rfl),
        lintegral_lintegral_swap (f := fun ω r => H (r,ω)) (hh.comp measurable_swap).aemeasurable]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hh' : Measurable[F r] (fun ω => H (r,ω)) :=
        (had r).mul (measurable_const.mul (rate_past hf r).1.ennreal_toReal).ennreal_ofReal
      erw [set_project hm hn hr.2 (F.mono hr.1.le _ hB) hh']
      exact lintegral_congr fun _ => (mul_assoc _ _ _).symm

end Unified.Local16
