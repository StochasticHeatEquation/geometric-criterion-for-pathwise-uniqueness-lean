import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} {N : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}

namespace Gap

lemma project (hn : N ≤ m) {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hm : StronglyMeasurable[N] g) :
    (∫ ω, g ω * f ω ∂P) = ∫ ω, g ω * P[f | N] ω ∂P := by
  have hi : Integrable (g * f) P := memLp_one_iff_integrable.mp (hg.mul hf)
  exact (integral_condExp (μ:=P) (f:=g*f) hn).symm.trans
    (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hm hi (hf.integrable one_le_two)))

lemma dual (hn : N ≤ m) {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, P[g|N] ω * f ω ∂P) = ∫ ω, g ω * P[f|N] ω ∂P := by
  rw [project hn hf (hg.condExp one_le_two) stronglyMeasurable_condExp]
  conv_rhs => arg 2; ext ω; rw [mul_comm]
  rw [project hn hg (hf.condExp one_le_two) stronglyMeasurable_condExp]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

lemma test_event (hn : N ≤ m) (hx : MeasurePreserving X Q P)
    (hr : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Q.real (X ⁻¹' A ∩ Y ⁻¹' B) = ∫ ω in A, P[B.indicator (fun _ => (1:ℝ)) | N] ω ∂P)
    {f : Ω → ℝ} (hm : Measurable f) (hf : MemLp f 2 P) {B : Set Ω} (hB : MeasurableSet B) :
    (∫ z in Y ⁻¹' B, f (X z) ∂Q) = ∫ ω in B, P[f|N] ω ∂P := by
  let g := B.indicator (fun _ => (1:ℝ))
  have hg : MemLp g 2 P := (memLp_const _).indicator hB.nullMeasurableSet
  have hnng : 0 ≤ᵐ[P] P[g|N] :=
    condExp_nonneg (ae_of_all _ fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  have he : (Q.restrict (Y ⁻¹' B)).map X =
      P.withDensity (fun ω => ENNReal.ofReal (P[g|N] ω)) := by
    ext A hA
    rw [Measure.map_apply hx.measurable hA,Measure.restrict_apply (hx.measurable hA),
      withDensity_apply _ hA,← ofReal_integral_eq_lintegral_ofReal
        (integrable_condExp.integrableOn) (ae_restrict_of_ae hnng)]
    simpa only [g,measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      using (congrArg ENNReal.ofReal (hr A B hA hB))
  rw [← integral_map hx.measurable.aemeasurable hm.aestronglyMeasurable,he,
    integral_withDensity_eq_integral_toReal_smul
      ((stronglyMeasurable_condExp.mono hn).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ ((dual hn hf hg).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hnng] with ω hw
    rw [ENNReal.toReal_ofReal hw,smul_eq_mul]
  · rw [← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards with ω
    by_cases hw : ω ∈ B <;> simp [g,hw]

lemma regression (hn : N ≤ m) (hx : MeasurePreserving X Q P) (hy : MeasurePreserving Y Q P)
    (hr : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Q.real (X ⁻¹' A ∩ Y ⁻¹' B) = ∫ ω in A, P[B.indicator (fun _ => (1:ℝ)) | N] ω ∂P)
    {f : Ω → ℝ} (hm : Measurable f) (hf : MemLp f 2 P) :
    (P[f|N] ∘ Y) =ᵐ[Q] Q[f ∘ X | m.comap Y] := by
  have hc : Integrable (P[f|N]) P := integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq hy.measurable.comap_le
    ((hf.comp_measurePreserving hx).integrable one_le_two)
    (fun _ _ _ => ((hy.integrable_comp hc.1).mpr hc).integrableOn) ?_ ?_
  · intro S hS _
    obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
    change (∫ z in Y ⁻¹' B, P[f|N] (Y z) ∂Q) = ∫ z in Y ⁻¹' B, f (X z) ∂Q
    rw [test_event hn hx hr hm hf hB, ← setIntegral_map hB
      (show AEStronglyMeasurable (P[f|N]) (Q.map Y) by rw [hy.map_eq]; exact hc.1)
      hy.measurable.aemeasurable,hy.map_eq]
  · exact ((stronglyMeasurable_condExp.mono hn).comp_measurable
      (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

end Gap
end Unified.Couple
#print axioms Unified.Couple.Gap.regression
