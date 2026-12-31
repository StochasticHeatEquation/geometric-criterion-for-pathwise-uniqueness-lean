import Unified.Local20.TruncatedInput
import Unified.Local20.CutTail
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The unit comparison rectangle of LocalComparison.lean at 24c8b2aa.
Both weighted and unweighted sections are integrable on the product. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20

def strip : Set (ℝ × ℝ) := univ ×ˢ Icc (-(1/2)) (1/2)

theorem measurable_strip : MeasurableSet strip :=
  MeasurableSet.univ.prod measurableSet_Icc

abbrev rectangle : Measure (ℝ × ℝ) := slab.restrict strip

theorem rectangle_eq : rectangle = slabTime.prod (volume.restrict (Icc (-(1/2)) (1/2))) := by
  rw [rectangle, slab, strip, ← Measure.prod_restrict, Measure.restrict_univ]

instance rectangle_probability : IsProbabilityMeasure rectangle := by
  constructor
  rw [rectangle_eq, ← univ_prod_univ, Measure.prod_prod]
  norm_num [slabTime, Real.volume_Icc]

theorem rectangle_ae : ∀ᵐ p ∂rectangle, p.1 ∈ Icc (0:ℝ) 1 ∧ |p.2| ≤ 1/2 := by
  filter_upwards [ae_restrict_of_ae slab_time_ae,ae_restrict_mem measurable_strip]
    with p hp hh using ⟨hp, abs_le.mpr hh.2⟩

theorem rect_lower : ∃ c : ℝ, 0 < c ∧ ∀ᵐ p ∂rectangle, c ≤ weight p := by
  obtain ⟨c,hc,he⟩ := compact_min (by norm_num : (0:ℝ) ≤ 1/2)
  refine ⟨c,hc,?_⟩
  filter_upwards [rectangle_ae] with p hp
  exact (he p hp.1 hp.2).trans (mul_le_of_le_one_left (weight_pos hp.1.2 p.2).le (decay_le p))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : Ω → Field}

omit [IsFiniteMeasure P] in
theorem rect_integrable (hx : FiniteWeighted P 2 X)
    (hm : AEStronglyMeasurable (Function.uncurry X) (P.prod rectangle)) :
    Integrable (fun q : Ω × ℝ × ℝ => weight q.2 * X q.1 q.2) (P.prod rectangle) ∧
    Integrable (Function.uncurry X) (P.prod rectangle) := by
  have hw : Integrable (fun q : Ω × ℝ × ℝ => weight q.2 * X q.1 q.2) (P.prod rectangle) := by
    have h : AEStronglyMeasurable (fun q : Ω × ℝ × ℝ => weight q.2 * X q.1 q.2)
        (P.prod rectangle) := (measurable_weight.comp measurable_snd).aestronglyMeasurable.mul hm
    refine ⟨h, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ h.eNorm]
    refine (lintegral_mono_ae ?_).trans_lt hx.integrable.hasFiniteIntegral
    filter_upwards [hx.meas,hx.finite] with ω hω hf
    have hs : Measurable (weight • X ω) := measurable_weight.smul hω
    change (∫⁻ p, ‖(weight • X ω) p‖ₑ ∂rectangle) ≤ ‖normAt 2 X ω‖ₑ
    rw [← eLpNorm_one_eq_lintegral_eNorm hs.aestronglyMeasurable]
    refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      ((eLpNorm_mono_measure _ (Measure.restrict_le_self (μ := slab))).trans_eq ?_)
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hs.aestronglyMeasurable,
      normAt,Real.eNorm_of_nonneg (wNorm_nonneg _ _),wNorm,ENNReal.ofReal_toReal hf]
    norm_num
  obtain ⟨c,hc,hmin⟩ := rect_lower
  refine ⟨hw, (hw.norm.const_mul c⁻¹).mono' hm ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae hmin] with q hq
  simp only [Function.uncurry, norm_mul]
  rw [Real.norm_of_nonneg (hc.le.trans hq),← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) ((le_inv_mul_iff₀ hc).mpr
    (by rw [mul_one]; exact hq) : 1 ≤ c⁻¹ * weight q.2)

omit [IsFiniteMeasure P] in
theorem rect_pred_integrable (hx : FiniteWeighted P 2 X)
    (p : Tail.Pred F (readField X)) :
    Integrable (Function.uncurry X) (P.prod rectangle) := by
  apply (rect_integrable hx ?_).2
  refine p.meas.aestronglyMeasurable.congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae rectangle_ae] with q hq
  simp only [readField, Real.coe_toNNReal _ hq.1.1, Prod.mk.eta, Function.uncurry]

end Unified.Local20

#check Unified.Local20.rect_pred_integrable
#print axioms Unified.Local20.rect_lower
#print axioms Unified.Local20.rect_integrable
#print axioms Unified.Local20.rect_pred_integrable
