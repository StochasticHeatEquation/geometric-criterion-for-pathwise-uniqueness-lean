/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Joint/Power.lean. -/
import Unified.Local17.PinJointSpatial

open MeasureTheory Filter Set Unified Translation G17Closed.Conditional
open scoped Topology NNReal ENNReal
noncomputable section
namespace G17Closed.Joint

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

theorem power_mean (ν : Measure E) {p : ℝ} (hp : 1 ≤ p)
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

variable {P : Measure Ω} [IsProbabilityMeasure P]

theorem prob_power {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ^ a ∂P) ≤ (∫⁻ ω, f ω ∂P)^a := by
  have h := power_mean P (one_le_div ha |>.mpr ha') (hf.pow_const a)
  simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ ha.ne', ENNReal.rpow_one,
    one_div,inv_inv,measure_univ,ENNReal.one_rpow,mul_one] using h

theorem integrated_power (ν : Measure E) [SFinite ν] {p : ℝ} (hp : 1 ≤ p)
    (f : Ω → E → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    {D : ℝ≥0∞}
    (h : ∀ᵐ y ∂ν, (∫⁻ ω, f ω y ^ p ∂P) ≤ D^p) :
    (∫⁻ ω, (∫⁻ y, f ω y ∂ν)^p ∂P) ^ (1/p : ℝ) ≤ D * ν univ := by
  have hp' := zero_lt_one.trans_le hp
  have he : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp').mpr hp)
  have hb : (∫⁻ ω, ∫⁻ y, f ω y ^ p ∂ν ∂P) ≤ D^p * ν univ := by
    rw [lintegral_lintegral_swap (hf.pow_const p).aemeasurable,← lintegral_const]
    exact lintegral_mono_ae h
  let M := (ν univ)^(1-1/p : ℝ)
  have hj : (∫⁻ ω, (∫⁻ y, f ω y ∂ν)^p ∂P) ≤ (D^p * ν univ) * M^p := by
    apply le_trans _ (mul_le_mul_left hb _)
    rw [← lintegral_mul_const _ (hf.pow_const p).lintegral_prod_right]
    apply lintegral_mono
    intro ω
    have hs := power_mean ν hp (f:=f ω) (hf.comp (measurable_const.prodMk measurable_id))
    apply (ENNReal.rpow_le_rpow hs hp'.le).trans_eq
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le,← ENNReal.rpow_mul,one_div_mul_cancel hp'.ne',ENNReal.rpow_one]
  apply (ENNReal.rpow_le_rpow hj (by positivity : 0 ≤ 1/p)).trans_eq
  have hi : 0 ≤ 1/p := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hi,ENNReal.mul_rpow_of_nonneg _ _ hi,
    ← ENNReal.rpow_mul,← ENNReal.rpow_mul,mul_one_div_cancel hp'.ne',ENNReal.rpow_one,
    ENNReal.rpow_one,mul_assoc]
  unfold M
  rw [← ENNReal.rpow_add_of_nonneg _ _ hi he,add_sub_cancel,ENNReal.rpow_one]

end G17Closed.Joint
