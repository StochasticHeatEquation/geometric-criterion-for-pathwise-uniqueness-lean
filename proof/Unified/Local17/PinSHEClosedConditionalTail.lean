/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/Tail.lean. -/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# From a clock tail bound to moments

Analytic step of `noise-clock-proof.tex` at 18fb9f052e99a61acfba9a4222d2652071663594.
The stochastic tail estimate is an input. The variables are the maximal norm and
the clock increment, and both can take infinite values.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace G17Closed.Conditional
noncomputable section

private lemma kernel_bound {b : ℝ} (hb : 1 < b) (a : ℝ≥0∞) :
    (∫⁻ u : ℝ in Ioi 0, min 1 (a / ENNReal.ofReal (u ^ b))) ≤
      ENNReal.ofReal (b / (b - 1)) * a ^ (1 / b) := by
  have bp : 0 < b := by linarith
  have hp : 0 < 1 / b := by positivity
  by_cases hz : a = 0
  · simp [hz]
  by_cases ht : a = ∞
  · rw [ht, ENNReal.top_rpow_of_pos hp, ENNReal.mul_top (by
      exact (ENNReal.ofReal_pos.mpr (div_pos bp (sub_pos.mpr hb))).ne')]
    exact le_top
  let c := a.toReal ^ (1/b)
  have ha := ENNReal.toReal_pos hz ht
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  have he : a = ENNReal.ofReal (c ^ b) := by
    unfold c
    rw [← Real.rpow_mul ha.le, one_div_mul_cancel bp.ne', Real.rpow_one,
      ENNReal.ofReal_toReal ht]
  have hn : -b < -1 := by linarith
  rw [← Ioc_union_Ioi_eq_Ioi hc.le, lintegral_union measurableSet_Ioi
    (show Disjoint (Ioc 0 c) (Ioi c) from disjoint_left.mpr fun x hx hx' => (not_lt.mpr hx.2) hx')]
  calc
    _ ≤ (∫⁻ _u : ℝ in Ioc 0 c, (1 : ℝ≥0∞)) +
        ∫⁻ u : ℝ in Ioi c, a * ENNReal.ofReal (u ^ (-b)) := by
      apply add_le_add (lintegral_mono fun _ => min_le_left _ _)
      refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
      have hu' := hc.trans (mem_Ioi.mp hu)
      rw [Real.rpow_neg hu'.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hu' _)]
      exact min_le_right _ _
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul,
        lintegral_const_mul _ (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hn hc)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using
                Real.rpow_nonneg (hc.trans hx).le _),
        integral_Ioi_rpow_of_lt hn hc]
      have he' : a ^ (1 / b) = ENNReal.ofReal c := by
        unfold c
        rw [← ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_toReal ht]
      have hpos : 0 < b - 1 := by linarith
      have hneg : 0 ≤ -c ^ (-b + 1) / (-b + 1) :=
        div_nonneg_of_nonpos (by exact neg_nonpos.mpr (Real.rpow_nonneg hc.le _)) (by linarith)
      rw [he', he, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
        ← ENNReal.ofReal_add hc.le (mul_nonneg (Real.rpow_nonneg hc.le _) hneg),
        ← ENNReal.ofReal_mul' hc.le]
      congr 1
      rw [← mul_div_assoc, mul_neg, ← Real.rpow_add hc, show b + (-b + 1) = 1 by ring,
        Real.rpow_one, show -b + 1 = -(b - 1) by ring, neg_div_neg_eq]
      field_simp
      ring

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

private lemma restrict_support {μ : Measure Ω} {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (h : (∫⁻ x, f x ∂μ) ≠ ∞) : SigmaFinite (μ.restrict (Function.support f)) := by
  let S (n : ℕ) := {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ f x}
  let T := Function.support f
  refine Measure.sigmaFinite_of_countable ((countable_range S).insert Tᶜ) ?_ ?_
  · rintro s (rfl | ⟨n, rfl⟩)
    · rw [Measure.restrict_apply ((measurableSet_support hf).compl), compl_inter_self, measure_empty]; exact ENNReal.zero_lt_top
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    refine (meas_ge_le_lintegral_div hf.aemeasurable (by simp) (by simp)).trans_lt ?_
    exact ENNReal.div_lt_top h (by simp)
  · apply eq_univ_of_forall
    intro x
    by_cases hx : f x = 0
    · exact mem_sUnion.mpr ⟨Tᶜ, mem_insert _ _, by simpa [T]⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
    exact mem_sUnion.mpr ⟨S n, mem_insert_of_mem _ (mem_range_self n),
      (ENNReal.inv_le_inv.mpr (le_self_add)).trans hn.le⟩

private lemma strict_layer (μ : Measure Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ u : ℝ in Ioi 0, μ {x | ENNReal.ofReal u < f x} := by
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hf.aemeasurable]
  apply lintegral_congr_ae
  have hc : {u : ℝ | 0 < u ∧ μ {x | ENNReal.ofReal u ≤ f x} ≠
      μ {x | ENNReal.ofReal u < f x}}.Countable :=
    MapsTo.countable_of_injOn (f := ENNReal.ofReal) (fun _ h => h.2)
      (fun _ h _ k => (ENNReal.ofReal_eq_ofReal_iff h.1.le k.1.le).mp)
      (countable_meas_le_ne_meas_lt μ f)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae
    (show ∀ᵐ u ∂(volume : Measure ℝ), ¬ (0 < u ∧ μ {x | ENNReal.ofReal u ≤ f x} ≠
      μ {x | ENNReal.ofReal u < f x}) from ae_iff.mpr (by simpa using hc.measure_zero volume))]
    with u hu h
  exact by_contra fun hn => h ⟨hu, hn⟩

private lemma integrate_kernel (μ : Measure Ω) {A : Ω → ℝ≥0∞} (hA : Measurable A)
    {b : ℝ} (hb : 1 < b) :
    (∫⁻ u : ℝ in Ioi 0, ∫⁻ x, min 1 (A x / ENNReal.ofReal (u ^ b)) ∂μ) ≤
      ENNReal.ofReal (b / (b - 1)) * ∫⁻ x, A x ^ (1 / b) ∂μ := by
  have bp : 0 < b := by linarith
  have hpow : Measurable (fun x => A x ^ (1 / b)) := by fun_prop
  by_cases ht : (∫⁻ x, A x ^ (1 / b) ∂μ) = ∞
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (div_pos bp (sub_pos.mpr hb))).ne']
    exact le_top
  let T := Function.support (fun x => A x ^ (1 / b))
  have : SigmaFinite (μ.restrict T) := restrict_support hpow ht
  have hrest (u : ℝ) : (∫⁻ x in T, min 1 (A x / ENNReal.ofReal (u ^ b)) ∂μ) =
      (∫⁻ x, min 1 (A x / ENNReal.ofReal (u ^ b)) ∂μ) := by
    apply setLIntegral_eq_of_support_subset
    intro x hx
    have hx' : A x ≠ 0 := by
      intro h
      simp [Function.mem_support, h] at hx
    change A x ^ (1 / b) ≠ 0
    simp [ENNReal.rpow_eq_zero_iff, hx', bp.le]
  simp_rw [← hrest]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  refine (lintegral_mono (fun x => kernel_bound hb (A x))).trans ?_
  rw [lintegral_const_mul _ hpow]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- Integrate the stable clock tail, including for restricted marks. No
finiteness or normalization of the ambient measure is needed. -/
public theorem clock_tail_moment (μ : Measure Ω) {X A : Ω → ℝ≥0∞} (hX : Measurable X)
    (hA : Measurable A) {α q : ℝ} (hq : 0 < q) (hqa : q < α) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (tail : ∀ l : ℝ, 0 < l → μ {x | ENNReal.ofReal l < X x} ≤
      C * ∫⁻ x, min 1 (A x / ENNReal.ofReal (l ^ α)) ∂μ) :
    (∫⁻ x, X x ^ q ∂μ) ≤
      C * ENNReal.ofReal (α / (α - q)) * ∫⁻ x, A x ^ (q / α) ∂μ := by
  have hb : 1 < α / q := (one_lt_div hq).mpr hqa
  have he := integrate_kernel μ hA hb
  rw [show α / q / (α / q - 1) = α / (α - q) by
        rw [div_sub_one hq.ne', div_div_div_cancel_right₀ hq.ne'],
      show 1 / (α / q) = q / α by rw [one_div, inv_div]] at he
  rw [strict_layer μ (show Measurable (fun x => X x ^ q) by fun_prop), mul_assoc]
  refine le_trans ?_ (mul_le_mul_right he C)
  rw [← lintegral_const_mul' C _ hC]
  refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
  have hu' : 0 < u := hu
  have ht := tail (u ^ (1 / q)) (Real.rpow_pos_of_pos hu' _)
  rw [← Real.rpow_mul hu'.le, show 1 / q * α = α / q by ring] at ht
  refine (measure_mono fun x hx => ?_).trans ht
  change ENNReal.ofReal (u ^ (1 / q)) < X x
  rw [← ENNReal.rpow_lt_rpow_iff hq, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hu' _),
    ← Real.rpow_mul hu'.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  exact hx

/-- Conditional stable estimate in the event-testing formulation. Use the
same statement for a restricted mark interval at q = 1. -/
public theorem clock_tail_moment_on {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (μ : Measure Ω) (_hm : m ≤ m₀)
    {X A : Ω → ℝ≥0∞} (hX : Measurable X) (hA : Measurable A)
    {α q : ℝ} (hq : 0 < q) (hqa : q < α) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (tail : ∀ G : Set Ω, MeasurableSet[m] G → ∀ l : ℝ, 0 < l →
      μ ({x | ENNReal.ofReal l < X x} ∩ G) ≤
        C * ∫⁻ x in G, min 1 (A x / ENNReal.ofReal (l ^ α)) ∂μ) :
    ∀ G : Set Ω, MeasurableSet[m] G → (∫⁻ x in G, X x ^ q ∂μ) ≤
      C * ENNReal.ofReal (α / (α - q)) * ∫⁻ x in G, A x ^ (q / α) ∂μ := by
  intro G hG
  apply clock_tail_moment (μ.restrict G) hX hA hq hqa hC
  intro l hl
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hX)]
  exact tail G hG l hl

/-- Convert the stopped Gaussian approximation bound to its first moment. -/
public theorem approx_tail_moment (μ : Measure Ω) {X A : Ω → ℝ≥0∞} (hX : Measurable X)
    (hA : Measurable A)
    (tail : ∀ l : ℝ, 0 < l → μ {x | ENNReal.ofReal l < X x} ≤
      9 * (ENNReal.ofReal (l ^ 2))⁻¹ * ∫⁻ x, min (A x) (ENNReal.ofReal (l ^ 2)) ∂μ) :
    (∫⁻ x, X x ∂μ) ≤ 18 * ∫⁻ x, A x ^ (1 / 2 : ℝ) ∂μ := by
  have h := clock_tail_moment μ hX hA (α := 2) (q := 1) (by norm_num) (by norm_num)
    (C := 9) (by norm_num)
  have ht : ∀ l : ℝ, 0 < l → μ {x | ENNReal.ofReal l < X x} ≤
      9 * ∫⁻ x, min 1 (A x / ENNReal.ofReal (l ^ (2 : ℝ))) ∂μ := by
    intro l hl
    rw [Real.rpow_two]
    refine (tail l hl).trans_eq ?_
    let z := ENNReal.ofReal (l ^ 2)
    have hz : z ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hz)]
    congr 1
    apply lintegral_congr
    intro x
    change z⁻¹ * min (A x) z = min 1 (A x / z)
    rw [← ENNReal.div_eq_inv_mul, (show Monotone (fun t : ℝ≥0∞ => t / z) from
      fun _ _ hab => ENNReal.div_le_div_right hab z).map_min,
      ENNReal.div_self hz ENNReal.ofReal_ne_top, min_comm]
  norm_num at h ht ⊢
  exact h ht

/-- Event-tested conditional first moment for the Gaussian approximation. -/
public theorem approx_tail_moment_on {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] (μ : Measure Ω) (_hm : m ≤ m₀)
    {X A : Ω → ℝ≥0∞} (hX : Measurable X) (hA : Measurable A)
    (tail : ∀ G : Set Ω, MeasurableSet[m] G → ∀ l : ℝ, 0 < l →
      μ ({x | ENNReal.ofReal l < X x} ∩ G) ≤
        9 * (ENNReal.ofReal (l ^ 2))⁻¹ * ∫⁻ x in G, min (A x) (ENNReal.ofReal (l ^ 2)) ∂μ) :
    ∀ G : Set Ω, MeasurableSet[m] G → (∫⁻ x in G, X x ∂μ) ≤
      18 * ∫⁻ x in G, A x ^ (1 / 2 : ℝ) ∂μ := by
  intro G hG
  apply approx_tail_moment (μ.restrict G) hX hA
  intro l hl
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hX)]
  exact tail G hG l hl

end
end G17Closed.Conditional
