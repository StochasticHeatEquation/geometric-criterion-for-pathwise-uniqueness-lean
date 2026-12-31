import Unified.Local18.HeatLaw
import Unified.Local18.SiteTest

/-! Evaluation of the mean measure and Fubini in the initial measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Local18.Reuse17.Physical
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

variable {T : ℝ≥0} {r : ℝ} {A : Set ℝ}


variable {f : ℝ → ℝ} {B : ℝ}

theorem density_mean (h : HeatLaw P μ X) (ht : 0 < T)
    (mf : Measurable f) (pf : ∀ z, 0 ≤ f z) (bf : ∀ z, f z ≤ B) :
    Integrable (fun ω => ∫ z, f z ∂(X T ω : Measure ℝ)) P ∧
      (∫ ω, (∫ z, f z ∂(X T ω : Measure ℝ)) ∂P) = ∫ z, evolve μ T z * f z := by
  obtain ⟨my,e⟩ := h T ht
  have mx : Measurable (fun ω => (X T ω : Measure ℝ)) := measurable_subtypeVal.comp my
  have ht' := NNReal.coe_pos.mpr ht
  have bd (z : ℝ) : ‖f z‖ ≤ B := (Real.norm_of_nonneg (pf z)).le.trans (bf z)
  have int (η : FM) : Integrable f (η : Measure ℝ) :=
    Integrable.of_bound mf.aestronglyMeasurable B (ae_of_all _ bd)
  have ip := (HeatStart.integrable μ ht').mul_bdd mf.aestronglyMeasurable (ae_of_all _ bd)
  have pp (z : ℝ) := mul_nonneg (nonneg μ T z) (pf z)
  have pe (ω : Ω) : 0 ≤ ∫ z, f z ∂(X T ω : Measure ℝ) := integral_nonneg pf
  have L : (∫⁻ ω, ENNReal.ofReal (∫ z, f z ∂(X T ω : Measure ℝ)) ∂P) =
      ENNReal.ofReal (∫ z, evolve μ T z * f z) := by
    trans ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (f z) ∂(X T ω : Measure ℝ) ∂P
    · exact lintegral_congr fun ω =>
        ofReal_integral_eq_lintegral_ofReal (int (X T ω)) (ae_of_all _ pf)
    rw [← Measure.lintegral_bind mx.aemeasurable mf.ennreal_ofReal.aemeasurable,e,
      lintegral_withDensity_eq_lintegral_mul _
        (Mild.evolve_bounded μ ht').1.measurable.ennreal_ofReal mf.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal ip (ae_of_all _ pp)]
    exact lintegral_congr fun z => (ENNReal.ofReal_mul (nonneg μ T z)).symm
  have i : Integrable (fun ω => ∫ z, f z ∂(X T ω : Measure ℝ)) P :=
    ⟨((measurable_pairing mf pf).comp my).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ pe)).mpr (L.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ pe)] at L
  exact ⟨i,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg pe) (integral_nonneg pp)).mp L⟩

theorem borel_mean (h : HeatLaw P μ X) (ht : 0 < T)
    (mf : Measurable f) (pf : ∀ z, 0 ≤ f z) (bf : ∀ z, f z ≤ B) :
    Integrable (fun ω => ∫ z, f z ∂(X T ω : Measure ℝ)) P ∧
      (∫ ω, (∫ z, f z ∂(X T ω : Measure ℝ)) ∂P) =
        ∫ x, (∫ z, heatKernel T (z-x) * f z) ∂(μ : Measure ℝ) := by
  obtain ⟨i,e⟩ := density_mean h ht mf pf bf
  refine ⟨i,e.trans ?_⟩
  unfold evolve
  simp_rw [← integral_mul_const]
  apply integral_integral_swap (f := fun z x => heatKernel T (z-x) * f z)
  exact (product_integrable μ (NNReal.coe_pos.mpr ht)).mul_bdd
    (mf.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_of_nonneg (pf p.1)).le.trans (bf p.1))

end Unified.Local18
