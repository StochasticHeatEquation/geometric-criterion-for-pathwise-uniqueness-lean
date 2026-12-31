import Unified.MildSemigroup
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

/-! Turn the bounded continuous tests into a measure identity. -/
open MeasureTheory ProbabilityTheory Set Filter Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {U : Ω → FiniteMeasure ℝ}

def meanMeasure (P : Measure Ω) (U : Ω → FiniteMeasure ℝ) : Measure ℝ :=
  P.bind (fun ω => (U ω : Measure ℝ))

theorem mean_lintegral (hm : Measurable U) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂meanMeasure P U) = ∫⁻ ω, ∫⁻ y, f y ∂(U ω : Measure ℝ) ∂P :=
  Measure.lintegral_bind (measurable_subtypeVal.comp hm).aemeasurable hf.aemeasurable

theorem mean_finite (hm : Measurable U) (hi : Integrable (fun ω => ((U ω).mass : ℝ)) P) :
    IsFiniteMeasure (meanMeasure P U) := by
  have h := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at h
  constructor
  have he := mean_lintegral (P := P) hm (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [lintegral_const,one_mul,← FiniteMeasure.ennreal_mass] at he
  rw [he]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal] using h

theorem mean_integral (hm : Measurable U) {g : ℝ → ℝ} (hg : Measurable g)
    (hn : ∀ y, 0 ≤ g y) {C : ℝ} (hc : ∀ y, ‖g y‖ ≤ C)
    (hi : Integrable (fun ω => pair (U ω) g) P) :
    (∫ y, g y ∂meanMeasure P U) = ∫ ω, pair (U ω) g ∂P := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hg.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω => show 0 ≤ pair (U ω) g from
      integral_nonneg hn)) hi.1,mean_lintegral hm hg.ennreal_ofReal]
  congr 1
  apply lintegral_congr
  intro ω
  have hint : Integrable g (U ω : Measure ℝ) :=
    (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hc)
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hn)).symm

def diffuse (t : ℝ) (ρ : Measure ℝ) : Measure ℝ :=
  (ρ.prod (gaussianReal 0 1)).map (fun z => Real.sqrt t * z.2 + z.1)

instance (t : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] : IsFiniteMeasure (diffuse t ρ) := by
  unfold diffuse
  infer_instance

theorem diffuse_integral (t : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] (f : ℝ →ᵇ ℝ) :
    (∫ y, f y ∂diffuse t ρ) = ∫ y, heat f t y ∂ρ := by
  let G := fun z : ℝ × ℝ => Real.sqrt t * z.2 + z.1
  have hm : Measurable G := by unfold G; fun_prop
  have hi : Integrable (fun z => f (G z)) (ρ.prod (gaussianReal 0 1)) :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  rw [diffuse,integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,integral_prod _ hi]
  rfl

theorem diffuse_lintegral (t : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂diffuse t ρ) =
      ∫⁻ y, ∫⁻ z, f (Real.sqrt t * z + y) ∂gaussianReal 0 1 ∂ρ := by
  have hm : Measurable (fun z : ℝ × ℝ => Real.sqrt t * z.2 + z.1) := by fun_prop
  rw [diffuse,lintegral_map hf hm]
  exact lintegral_prod _ (hf.comp hm).aemeasurable

end Unified.Local16
