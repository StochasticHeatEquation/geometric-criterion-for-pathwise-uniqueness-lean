import Untilting
import Unified.Local16.Projection

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

theorem exp_weight_mart (hz : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) {A : Ω → ℝ} {s t : ℝ≥0}
    (hst : s ≤ t) (ha : Measurable[F s] A) :
    (∫⁻ ω, ‖A ω * Z t ω‖ₑ ∂P) = ∫⁻ ω, ‖A ω * Z s ω‖ₑ ∂P := by
  have he : Measurable[F s] (fun ω => ‖A ω‖ₑ) := by
    let : MeasurableSpace Ω := F s
    exact ha.eNorm
  have h := Local16.Bias.project hz hn hst he
  rw [Local16.Bias.law,lintegral_withDensity_eq_lintegral_mul _
    ((hz.1 t).measurable.mono (F.le _) le_rfl).ennreal_ofReal (he.mono (F.le _) le_rfl)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [hn] with ω hw
    rw [eNorm_mul,mul_comm,Real.eNorm_eq_ofReal_abs (Z t ω),abs_of_nonneg (hw t)]
    rfl
  · apply lintegral_congr_ae
    filter_upwards [hn] with ω hw
    rw [eNorm_mul,mul_comm,Real.eNorm_eq_ofReal_abs (Z s ω),abs_of_nonneg (hw s)]

theorem stopped_aux_int (hz : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) {A : ℝ × Ω → ℝ}
    (he : ∀ s ∈ Ioc 0 T, ∀ᵐ ω ∂P, A (s,ω) =
      weightedRate p s ω * Z s.toNNReal ω)
    (hm : ∀ s ∈ Ioc 0 T, Measurable[F s.toNNReal] (weightedRate p s))
    (hm' : Measurable (Function.uncurry (weightedRate p)))
    (hi : Integrable A ((volume.restrict (Ioc 0 T)).prod P)) :
    Integrable (fun z : ℝ × Ω => weightedRate p z.1 z.2 * Z T.toNNReal z.2)
      ((volume.restrict (Ioc 0 T)).prod P) := by
  have hme : Measurable (fun z : ℝ × Ω => weightedRate p z.1 z.2 * Z T.toNNReal z.2) :=
    hm'.mul (((hz.1 _).measurable.mono (F.le _) le_rfl).comp measurable_snd)
  refine ⟨hme.aestronglyMeasurable,?_⟩
  have hl := hi.2
  unfold HasFiniteIntegral at hl ⊢
  rw [lintegral_prod _ hme.enorm.aemeasurable]
  rw [lintegral_prod _ hi.aemeasurable.enorm] at hl
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hl
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  refine (exp_weight_mart hz hn (Real.toNNReal_mono hs.2) (hm s hs)).trans ?_
  apply lintegral_congr_ae
  filter_upwards [he s hs] with ω hw
  rw [hw]

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.exp_weight_mart
#print axioms Unified.Theory13.DC30.exp_weight_mart
#check Unified.Theory13.DC30.stopped_aux_int
#print axioms Unified.Theory13.DC30.stopped_aux_int
