import MarkedFlux
import Unified.ResolveUntiltFTC

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

/-- Exponential primitive for the signed (heat plus noise) generator. -/
theorem signed_primitive (hT : 0 ≤ T) {f : ℝ → ℝ} (hi : IntegrableOn f (Ioc 0 T)) :
    (∫ v in Ioc 0 T, Real.exp (∫ x in Ioc 0 v, f x) * f v) =
      Real.exp (∫ v in Ioc 0 T, f v) - 1 := by
  let H := fun v => ∫ x in (0:ℝ)..v, f x
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hi
  have h0 : (0:ℝ) ∈ uIcc 0 T := by simp
  have hc : AbsolutelyContinuousOnInterval H 0 T :=
    hh.absolutelyContinuousOnInterval_intervalIntegral h0
  let B := ∫ x in Ioc 0 T, ‖f x‖
  have hr : MapsTo H (uIcc 0 T) (Icc (-B) B) := by
    rw [uIcc_of_le hT]
    intro x hx
    unfold H
    rw [intervalIntegral.integral_of_le hx.1]
    apply abs_le.mp
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_set hi.norm (ae_of_all _ fun _ => norm_nonneg _)
        (ae_of_all _ fun _ ha => Ioc_subset_Ioc_right hx.2 ha))
  obtain ⟨_,hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-B) B) isCompact_Icc
  have he := (hK.comp_absolutelyContinuousOnInterval hr hc).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT] at he
  have h1 : H 0 = 0 := by simp [H]
  have h2 : H T = ∫ x in Ioc 0 T, f x := intervalIntegral.integral_of_le hT
  simp only [Function.comp_apply,h1,h2,Real.exp_zero] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hh.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Ioc]
    with x hx hx'
  have hd : HasDerivAt H (f x) x := hx (by
    rw [uIcc_of_le hT]; exact ⟨hx'.1.le,hx'.2⟩) 0 h0
  rw [← intervalIntegral.integral_of_le hx'.1.le]
  exact hd.exp.deriv.symm

theorem mart_pull (hz : Martingale Z F P) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Ω → ℝ} (ha : Measurable[F s] A)
    (hi : Integrable (fun ω => A ω * Z t ω) P) :
    (∫ ω, A ω * Z t ω ∂P) = ∫ ω, A ω * Z s ω ∂P := by
  have hd := condExp_mul_of_stronglyMeasurable_left ha.stronglyMeasurable hi (hz.integrable t)
  change (∫ ω, (A * Z t) ω ∂P) = _
  rw [← integral_condExp (F.le s)]
  apply integral_congr_ae
  filter_upwards [hd,hz.2 hst] with ω hw hw'
  rw [hw,Pi.mul_apply,hw']

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.signed_primitive
#print axioms Unified.Theory13.DC30.signed_primitive
#check Unified.Theory13.DC30.mart_pull
#print axioms Unified.Theory13.DC30.mart_pull
