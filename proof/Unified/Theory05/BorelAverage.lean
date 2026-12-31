import Unified.Theory05.BorelHeat

noncomputable section
namespace Theory05.Walsh.Shift.Borel
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
  {Y : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {s : ℝ≥0} {K C : ℝ} {f : ℝ → ℝ}

def average (Q : Measure Ω) (Y : Ω → FiniteMeasure ℝ) : Measure ℝ :=
  Q.bind fun ω => (Y ω : Measure ℝ)

theorem pair_meas (hy : Measurable Y) (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) :
    Measurable (fun ω => pair (Y ω) f) := by
  have hm : Measurable (fun ω => (Y ω : Measure ℝ)) := measurable_subtypeVal.comp hy
  convert ((Measure.measurable_lintegral hf.ennreal_ofReal).comp hm).ennreal_toReal using 1
  funext ω
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hf.aestronglyMeasurable

theorem average_read (Q : Measure Ω) (hy : Measurable Y)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ C) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂average Q Y) =
      ∫⁻ ω, ENNReal.ofReal (pair (Y ω) f) ∂Q := by
  have hm : Measurable (fun ω => (Y ω : Measure ℝ)) := measurable_subtypeVal.comp hy
  rw [average,Measure.lintegral_bind hm.aemeasurable hf.ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun ω =>
    (ofReal_integral_eq_lintegral_ofReal (bounded_int hf hp hb (Y ω : Measure ℝ))
      (ae_of_all _ hp)).symm

def Tests (Q : Measure Ω) (Y : Ω → FiniteMeasure ℝ) (μ : FiniteMeasure ℝ)
    (s : ℝ≥0) (K : ℝ) : Prop :=
  ∀ g : ℝ →ᵇ ℝ, IsTest g → (∀ y, 0 ≤ g y) →
    Integrable (fun ω => pair (Y ω) g) Q ∧
      (∫ ω, pair (Y ω) g ∂Q) ≤ Real.exp K * pair μ (heat g s)

theorem smooth (hy : Measurable Y) (h : Tests Q Y μ s K) :
    SmoothOrder (average Q Y) (target μ s K) := by
  intro g hg hp
  have hb (x) : g x ≤ ‖g‖ := (le_abs_self _).trans (g.norm_coe_le_norm x)
  obtain ⟨hi,he⟩ := h g hg hp
  rw [average_read Q hy g.continuous.measurable hp hb,
    target_read g.continuous.measurable hp hb,on_continuous,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => integral_nonneg hp)]
  exact ENNReal.ofReal_le_ofReal he

/-- Only smooth comparisons enter this finiteness proof. -/
theorem mass (hy : Measurable Y) (h : Tests Q Y μ s K) :
    IsFiniteMeasure (average Q Y) ∧
      Integrable (fun ω => (Y ω : Measure ℝ).real univ) Q := by
  let _ := target_finite μ s K
  have ht := (on_open (smooth hy h) isOpen_univ).trans_lt (measure_lt_top _ _)
  have hm : Measurable (fun ω => (Y ω : Measure ℝ)) := measurable_subtypeVal.comp hy
  refine ⟨⟨ht⟩,((Measure.measurable_coe MeasurableSet.univ).comp hm).ennreal_toReal.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => measureReal_nonneg)).mpr ?_⟩
  rw [average,Measure.bind_apply MeasurableSet.univ hm.aemeasurable] at ht
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ht

end Theory05.Walsh.Shift.Borel
