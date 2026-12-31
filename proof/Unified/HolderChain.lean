import Unified.HolderChainMoment
import Unified.RegularCoupling
import Unified.RenewConditional

/-! A uniform first moment for the compact-interval Hölder size, with constants
chosen before the probability law and the random continuous profile. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Unified.Shift Unified.Shift.Endpoint Chain

theorem holder_chain {Ω : Type*} [MeasurableSpace Ω] {q H : ℝ}
    (hq : 1 ≤ q) (hH : 0 < H) (hβ : 1 < H*q) {K : ℝ≥0∞} (hK : K < ∞) (n : ℕ) :
    ∃ (ζ : ℝ) (C : ℝ≥0∞), 0 < ζ ∧ C < ∞ ∧
      ∀ (Q : Measure Ω) [IsProbabilityMeasure Q] (v : Ω → C(ℝ,ℝ≥0)), Measurable v →
        (∫⁻ ω, (v ω 0 : ℝ≥0∞) ^ q ∂Q) ≤ K →
        (∀ x z : ℝ, |x-z| ∈ Ioc (0:ℝ) 1 →
          (∫⁻ ω, ENNReal.ofReal |((v ω x : ℝ) - v ω z) / |x-z|^H| ^ q ∂Q) ≤ K) →
        (∫⁻ ω, holderSize n ζ (v ω) ∂Q) ≤ C := by
  have hq' := zero_lt_one.trans_le hq
  obtain ⟨ρ,hr,hr',ha⟩ := ratio_choice hq' hβ
  let ζ := Real.log ρ / Real.log (1/2)
  have hl := Real.log_neg (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hz : 0 < ζ := div_pos_of_neg_of_neg (Real.log_neg hr hr') hl
  have he : (1/2:ℝ)^ζ = ρ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold ζ
    rw [mul_div_cancel₀ _ hl.ne,Real.exp_log hr]
  let A := ∑' m, fee K (ratio q (H*q) ρ) m
  have hA : A < ∞ := lt_top_iff_ne_top.mpr
    (fee_finite hK.ne (by unfold ratio; positivity) ha)
  refine ⟨ζ,1 + K + (1+A) * ENNReal.ofReal (factor n ρ),hz,by finiteness,?_⟩
  intro Q _ v hv h0 h
  have hb := budget_bound hq' hH hr hv h
  have hm : Measurable (fun ω => 1 + (v ω 0 : ℝ≥0∞)^q) :=
    measurable_const.add (((ContinuousMap.measurable_eval 0).comp hv).coe_nnreal_ennreal.pow_const q)
  apply (lintegral_mono (fun ω => size_le n hq hr hr' hz he (v ω))).trans
  rw [lintegral_add_left hm,lintegral_add_left measurable_const,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
    lintegral_const,measure_univ,mul_one]
  exact add_le_add (add_le_add_right h0 1) (mul_le_mul_left (add_le_add_right hb 1) _)

end Unified.Regular
