import Unified.Local16.EntropyPrice
import Unified.Local16.Generator

/-! Center the exponential identity at the tangent line to the exponential
at mass one. The affine terms cancel using the true first moment. -/
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {M : ℝ≥0 → Ω → ℝ}
  {s t : ℝ≥0} {B : Set Ω} {c : ℝ}

theorem center_generator (hm : Martingale M F P) (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω)
    (hc : 0 ≤ c) (hst : s ≤ t) (hB : MeasurableSet[F s] B) {A : ℝ≥0∞}
    (he : (∫⁻ ω in B, ENNReal.ofReal (exp (-(c*M t ω))) ∂P) =
        (∫⁻ ω in B, ENNReal.ofReal (exp (-(c*M s ω))) ∂P) + A) :
    (∫⁻ ω in B, ENNReal.ofReal (remainderTest (M t ω) c) ∂P) =
      (∫⁻ ω in B, ENNReal.ofReal (remainderTest (M s ω) c) ∂P) + A := by
  let k := ENNReal.ofReal ((1+c)*exp (-c))
  let b := ENNReal.ofReal (c*exp (-c))
  have h (r : ℝ≥0) :
      (∫⁻ ω in B, ENNReal.ofReal (remainderTest (M r ω) c) ∂P) + k * P B =
        (∫⁻ ω in B, ENNReal.ofReal (exp (-(c*M r ω))) ∂P) +
          b * ENNReal.ofReal (∫ ω in B, M r ω ∂P) := by
    have hi : IntegrableOn (M r) B P := (hm.integrable r).integrableOn
    have hn' : 0 ≤ᵐ[P.restrict B] M r := ae_restrict_of_ae (hn.mono fun _ hw => hw r)
    have hb : Measurable (fun ω => b * ENNReal.ofReal (M r ω)) :=
      measurable_const.mul ((hm.1 r).measurable.mono (F.le r) le_rfl).ennreal_ofReal
    rw [← setLIntegral_const,← lintegral_add_right _ measurable_const,
      ofReal_integral_eq_lintegral_ofReal hi hn',← lintegral_const_mul' _ _ (show b ≠ ∞ from
        ENNReal.ofReal_ne_top),← lintegral_add_right _ hb]
    apply lintegral_congr_ae
    filter_upwards [hn'] with ω hw
    unfold k b
    rw [← ENNReal.ofReal_add (remainderTest_nonneg ..) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (exp_pos _).le
        (mul_nonneg (by positivity) hw)]
    unfold remainderTest
    congr 1
    ring
  apply (ENNReal.add_left_inj (show k * P B ≠ ∞ from
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P B))).mp
  rw [add_right_comm _ A,h t,h s,he,(hm.setIntegral_eq hst hB),add_right_comm]

theorem entropyPrice_zero (a : Index) : entropyPrice a 0 = ∞ := by
  by_contra h
  have hl : (∫⁻ c in Ioi (1:ℝ), ENNReal.ofReal (c ^ (a.val-2))) < ∞ := by
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr h)
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num)))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
    have hp : 0 < c := zero_lt_one.trans hc
    simp [Real.rpow_sub hp]
  have hi : IntegrableOn (fun c : ℝ => c ^ (a.val-2)) (Ioi 1) := by
    refine ⟨(by fun_prop),(hasFiniteIntegral_iff_norm _).mpr ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hl
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hc).le _)]
  have := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hi
  linarith [a.property.1]

end Unified.Local16
