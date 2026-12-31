import Unified.Local16.WeightedKernel

/-! Adapted from Actual 0fab9adc, Weighted/Deterministic.lean and Joint/Power.lean.
Cauchy–Schwarz under p_{D/2} dμ followed by Tonelli also covers μ = 0. -/
open MeasureTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local16.Weighted

def l2 (δ : ℝ) (f : ℝ × ℝ → ℝ≥0∞) := (∫⁻ p, f p ^ (2:ℝ) ∂strip 0 δ)^(1/2:ℝ)
def bridgeC := ENNReal.ofReal (factor 2 * 4) ^ (1/2:ℝ)

theorem bridgeC_finite : bridgeC ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top


private theorem power_mean {E : Type*} [MeasurableSpace E] (ν : Measure E) {p : ℝ} (hp : 1 ≤ p)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂ν) ≤ (∫⁻ x, f x ^ p ∂ν) ^ (1/p : ℝ) * (ν univ) ^ (1-1/p : ℝ) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simp
  have hh := Real.HolderConjugate.conjExponent h
  have he : 1/p.conjExponent = 1 - 1/p := by
    simp only [one_div]
    linarith [(Real.holderConjugate_iff.mp hh).2]
  simpa [he] using ENNReal.lintegral_mul_le_Lp_mul_Lq ν hh hf.aemeasurable
    (measurable_const (a:=(1 : ℝ≥0∞))).aemeasurable


def initial (μ : FiniteMeasure ℝ) (D : ℝ) (p : ℝ × ℝ) :=
  ENNReal.ofReal (w D p * HeatStart.evolve μ p.1 p.2)

theorem measurable_initial (μ : FiniteMeasure ℝ) (D : ℝ) : Measurable (initial μ D) := by
  have hk : Measurable (fun p : (ℝ × ℝ) × ℝ => heatKernel p.1.1 (p.1.2-p.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
      ?_ measurable_const
    fun_prop
  exact ((measurable_w D).mul
    (hk.stronglyMeasurable.integral_prod_right' (ν:=μ.toMeasure)).measurable).ennreal_ofReal

private theorem section_meas {f : ℝ × ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (p : ℝ × ℝ) : Measurable (f p) := hf.comp ((measurable_const (a:=p)).prodMk measurable_id)

theorem initial_bound (μ : FiniteMeasure ℝ) {D δ : ℝ} (hD : 4 ≤ D) (hδ : 0 ≤ δ) (hu : δ < 1) :
    l2 δ (initial μ D) ≤ bridgeC * ENNReal.ofReal (HeatStart.evolve μ (D/2) 0) := by
  have h : 0 < D/2 := by linarith
  let d := fun z => ENNReal.ofReal (heatKernel (D/2) z)
  have hd : Measurable d := (continuous_heatKernel h).measurable.ennreal_ofReal
  let ν := μ.toMeasure.withDensity d
  have hm : ν univ = ENNReal.ofReal (HeatStart.evolve μ (D/2) 0) := by
    rw [show ν = _ from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      HeatStart.evolve,ofReal_integral_eq_lintegral_ofReal (HeatStart.slice_integrable μ h 0)
        (ae_of_all _ fun _ => heatKernel_nonneg _ _)]
    simp only [zero_sub,heatKernel_neg,d]
  have : IsFiniteMeasure ν := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  let f := fun (p : ℝ × ℝ) (z : ℝ) => ENNReal.ofReal (quotient D 0 z p)
  have hf : Measurable (Function.uncurry f) := by
    have hk : Measurable (fun p : (ℝ × ℝ) × ℝ => heatKernel (p.1.1-0) (p.1.2-p.2)) := by
      unfold heatKernel
      refine Measurable.ite (measurableSet_lt measurable_const
        ((measurable_fst.comp measurable_fst).sub_const 0)) ?_ measurable_const
      fun_prop
    exact ((hk.mul ((measurable_w D).comp measurable_fst)).div
      ((continuous_heatKernel (show 0 < D/2-0 by linarith)).measurable.comp measurable_snd)).ennreal_ofReal
  have he : ∀ᵐ p ∂(strip 0 δ), initial μ D p = ∫⁻ z, f p z ∂ν := by
    have hp : ∀ᵐ p ∂(strip 0 δ), 0 < p.1 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono fun _ h => h.1
    filter_upwards [hp] with p ht
    rw [lintegral_withDensity_eq_lintegral_mul _ hd (show Measurable (f p) from
      section_meas hf p)]
    unfold initial HeatStart.evolve w
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((HeatStart.slice_integrable μ ht p.2).const_mul _)
      (ae_of_all _ fun _ => mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))]
    apply lintegral_congr
    intro z
    simp only [Pi.mul_apply,d,f,quotient,w,sub_zero,← ENNReal.ofReal_mul (heatKernel_nonneg _ _),
      mul_div_cancel₀ _ (heatKernel_pos h z).ne',mul_comm]
  have hi : (∫⁻ p, ∫⁻ z, f p z ^ (2:ℝ) ∂ν ∂(strip 0 δ)) ≤ ENNReal.ofReal (factor 2 * 4) * ν univ := by
    rw [lintegral_lintegral_swap (hf.pow_const (2:ℝ)).aemeasurable, ← lintegral_const]
    apply lintegral_mono
    intro z
    exact quotient_bound hD le_rfl hδ hu z
  unfold l2
  rw [← hm]
  have hj : (∫⁻ p, initial μ D p ^ (2:ℝ) ∂(strip 0 δ)) ≤
      (ENNReal.ofReal (factor 2 * 4) * ν univ) * ν univ := by
    apply le_trans _ (mul_le_mul_left hi _)
    rw [← lintegral_mul_const' _ _ (measure_ne_top ν univ)]
    apply lintegral_mono_ae
    filter_upwards [he] with p hp
    rw [hp]
    have h := power_mean ν (by norm_num : (1:ℝ) ≤ 2) (f:=f p)
      (section_meas hf p)
    apply (ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul,← ENNReal.rpow_mul]
    norm_num
  apply (ENNReal.rpow_le_rpow hj (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
  rw [mul_assoc,← sq,← ENNReal.rpow_natCast,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul]
  norm_num [bridgeC]

theorem half_weight {D : ℝ} (hD : 0 < D) (x : ℝ) :
    heatKernel (D/2) x ≤ 2 * heatKernel D x := by
  have h : 0 < D/2 := by positivity
  rw [heatKernel,heatKernel,ite_eq_left h,ite_eq_left hD,← mul_assoc]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · have e : Real.sqrt (2 * Real.pi * D) =
        Real.sqrt 2 * Real.sqrt (2 * Real.pi * (D/2)) := by
      rw [← Real.sqrt_mul (by norm_num)]
      ring_nf
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm _ (2:ℝ)]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num : Real.sqrt 2 ≤ 2) (by positivity)
  · apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

theorem heat_half (μ : FiniteMeasure ℝ) {D : ℝ} (hD : 0 < D) :
    HeatStart.evolve μ (D/2) 0 ≤ 2 * ∫ z, heatKernel D z ∂μ.toMeasure := by
  have hi := HeatStart.slice_integrable μ hD 0
  simp only [zero_sub,heatKernel_neg] at hi
  unfold HeatStart.evolve
  rw [← integral_const_mul]
  apply integral_mono (HeatStart.slice_integrable μ (by positivity) 0) (hi.const_mul _)
  intro x
  simpa only [zero_sub,heatKernel_neg] using half_weight hD x

end Unified.Local16.Weighted
