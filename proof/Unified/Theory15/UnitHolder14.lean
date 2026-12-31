import Unified.Theory15.UnitDecay14
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Weighted (unitBox bridge factor heat_slice)
namespace Unified.Theory15.UnitNoise14

theorem holder {a p : ℝ≥0∞} (ha : 0 < a) [ENNReal.HolderTriple p 2 a]
    (f : ℝ × ℝ → ℝ) : eLpNorm (decay • f) a unitBox ≤
      eLpNorm decay p unitBox * eLpNorm f 2 unitBox :=
  eLpNorm_smul_le_mul_eLpNorm_of_pos ha

theorem decay_finite {p : ℝ} (hp : 2 < p) : eLpNorm decay (ENNReal.ofReal p) unitBox ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hm : Measurable decay := by unfold decay; fun_prop
  have hf := finite_integral_one_add_norm (E:=ℝ) (μ:=volume)
    (show (Module.finrank ℝ ℝ : ℝ) < p/2 by simp <;> linarith)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
  have he (z : ℝ × ℝ) :
      ‖decay z‖ₑ ^ p = ENNReal.ofReal ((1+‖z.2‖)^(-(p/2:ℝ))) := by
    unfold decay
    rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      Real.inv_rpow (by positivity), Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),
      Real.rpow_neg (by positivity), Real.norm_eq_abs,show (1/2:ℝ)*p = p/2 by ring]
  unfold unitBox
  rw [lintegral_prod _ (hm.eNorm.pow_const p).aemeasurable]
  simp_rw [he]
  rw [lintegral_const]
  exact ENNReal.mul_ne_top hf.ne (by simp)

theorem decay_top : eLpNorm decay ∞ unitBox ≤ 1 := by
  have h : ∀ᵐ z ∂unitBox, ‖decay z‖ ≤ (1:ℝ) := by
    filter_upwards with z
    unfold decay
    rw [Real.norm_of_nonneg (by positivity)]
    apply inv_le_one_of_one_le₀
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + |z.2| by simp)
  rw [eLpNorm_exponent_top (show Measurable decay by unfold decay; fun_prop).aestronglyMeasurable]
  simpa using eLpNormEssSup_le_of_ae_bound h


theorem compare_two {a : ℝ} (ha : 1 < a) (ha' : a ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ × ℝ → ℝ,
      eLpNorm (decay • f) (ENNReal.ofReal a) unitBox ≤ C * eLpNorm f 2 unitBox := by
  rcases ha'.eq_or_lt with h|h
  · subst a
    refine ⟨1,ENNReal.one_ne_top,fun f => ?_⟩
    rw [ENNReal.ofReal_ofNat]
    exact (holder (p:=∞) (by norm_num : (0:ℝ≥0∞) < 2) f).trans
      (mul_le_mul_left decay_top _)
  have h0 := zero_lt_one.trans ha
  have hd := sub_pos.mpr h
  let p : ℝ := 2*a/(2-a)
  have hp : 2 < p := (lt_div_iff₀ hd).mpr (by linarith)
  have ht : Real.HolderTriple p 2 a :=
    ⟨by unfold p; field_simp <;> ring, lt_trans (by norm_num : (0:ℝ) < 2) hp, by norm_num⟩
  letI : ENNReal.HolderTriple (ENNReal.ofReal p) 2 (ENNReal.ofReal a) := by
    simpa using ht.ennrealOfReal
  exact ⟨_,decay_finite hp,holder (p:=ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr h0)⟩

end Unified.Theory15.UnitNoise14
