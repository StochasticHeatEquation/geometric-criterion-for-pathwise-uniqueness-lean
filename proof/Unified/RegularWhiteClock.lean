import Unified.RegularJumpClock

/-! The stopped Gaussian clock at the moment exponent 2/γ.
Hölder is applied with density equal to the square of the deterministic test. -/
open MeasureTheory SheTheorem Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Gaussian

theorem weighted_power {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {w f : A → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f)
    {K : ℝ≥0∞} (hk : (∫⁻ x, w x ∂μ) ≤ K) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, w x * f x ∂μ) ^ p ≤ K ^ (p-1) * ∫⁻ x, w x * f x ^ p ∂μ := by
  have hc := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity w) hc
    hf.aemeasurable (g := fun _ => 1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,one_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,lintegral_withDensity_eq_lintegral_mul μ hw hf,
    lintegral_withDensity_eq_lintegral_mul μ hw (hf.pow_const p)] at h
  have he : 1 / p.conjExponent * p = p-1 := by
    rw [div_mul_eq_mul_div,one_mul,div_eq_iff hc.symm.pos.ne',hc.sub_one_mul_conj]
  have h' := ENNReal.rpow_le_rpow h hc.nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ hc.nonneg,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    he,one_div_mul_cancel hc.pos.ne', ENNReal.rpow_one,mul_comm] at h'
  exact h'.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hk (sub_nonneg.mpr hp.le)) _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} {u : Paths.Field Ω}
    {γ q : ℝ} {g : Mild.Test} {K : ℝ≥0∞}

private def coeff (g : Mild.Test) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |g (p.1.toNNReal,p.2)| ^ (2:ℝ)

private def weight (τ : Ω → WithTop ℝ≥0) (u : Paths.Field Ω)
    (γ : ℝ) (ω : Ω) (p : ℝ × ℝ) :=
  if 0 < p.1.toNNReal ∧ (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω then
    Clock.power u (2*γ) ω p else 0

private theorem clock_split (hu : Paths.PredictableField F.predictable u)
    (hτ : IsStoppingTime F τ) (hg : Measurable g) (hγ : 0 ≤ γ) (T : ℝ≥0) (ω : Ω) :
    Tail.clock 2 0 T (stopField τ (integrand γ u g)) ω =
      ∫⁻ p, coeff g p * weight τ u γ ω p ∂Clock.spaceTime T := by
  have hp : Tail.Pred F (stopField τ (integrand γ u g)) :=
    (predictable_integrand hu γ hg).stopField hτ
  rw [Tail.prod_clock hp,NNReal.coe_zero,Clock.spaceTime]
  apply lintegral_congr
  intro p
  unfold stopField weight
  split_ifs
  · simp only [coeff,integrand,Clock.power,Real.eNorm_eq_ofReal_abs,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
      ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hγ,
      ENNReal.ofReal_coe_nnreal, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.rpow_mul,mul_comm γ (2:ℝ)]
  · simp

theorem white_clock_bound (hu : Paths.PredictableField F.predictable u)
    (hτ : IsStoppingTime F τ) (hg : Measurable g) (hγ : 0 < γ) (hγ' : γ < 1)
    (hq : q = 2/γ) (T : ℝ≥0) (hK : K < ∞)
    (hk : (∫⁻ p, ENNReal.ofReal |g (p.1.toNNReal,p.2)| ^ (2:ℝ) ∂Clock.spaceTime T) ≤ K) :
    (∫⁻ ω, Tail.clock 2 0 T (stopField τ (integrand γ u g)) ω ^ (q/2) ∂P) ≤
      K ^ (q/2-1) * ∫⁻ p, ENNReal.ofReal |g (p.1.toNNReal,p.2)| ^ (2:ℝ) *
        moment P τ u 2 p ∂Clock.spaceTime T := by
  have hp : 1 < q/2 := by rw [hq]; field_simp; linarith
  have hm : Measurable (coeff g) :=
    ((continuous_abs.measurable.comp (hg.comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal).pow_const _
  have hw (ω : Ω) : Measurable (weight τ u γ ω) :=
    Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ≥0))) (measurable_real_toNNReal.comp measurable_fst)).inter
      (measurableSet_le (measurable_real_toNNReal.comp measurable_fst).withTop_coe (measurable_const (a := τ ω))))
      (Clock.measurable_power hu _ ω) measurable_const
  have he (ω : Ω) (p : ℝ × ℝ) : weight τ u γ ω p ^ (q/2) = weight τ u 1 ω p := by
    unfold weight
    split_ifs
    · rw [Clock.power,Clock.power,← ENNReal.rpow_mul,show 2*γ*(q/2) = 2*1 by rw [hq]; field_simp]
    · exact ENNReal.zero_rpow_of_pos (zero_lt_one.trans hp)
  have hs := stopped_clock_mean (P := P) hu hτ (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) < 2) hg T
  rw [mul_one] at hs
  rw [← hs,← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg
    (sub_nonneg.mpr hp.le) hK.ne).ne]
  refine lintegral_mono fun ω => ?_
  rw [clock_split hu hτ hg hγ.le,clock_split hu hτ hg (by norm_num : (0:ℝ) ≤ 1)]
  simpa only [he] using weighted_power hm (hw ω) hk hp

end Unified.Regular
#print axioms Unified.Regular.weighted_power
#print axioms Unified.Regular.white_clock_bound
