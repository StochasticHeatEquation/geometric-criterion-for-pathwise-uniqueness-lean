/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Weighted/Root.lean. -/
import Unified.Local17.PinWeightedScale
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Weighted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def rootC (a p q : ℝ) (B D : ℝ≥0∞) :=
  (B * D^(q/(a*p))) ^ (1/q : ℝ)

theorem rootC_finite {a p q : ℝ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    {B D : ℝ≥0∞} (hb : B ≠ ⊤) (hd : D ≠ ⊤) : rootC a p q B D ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top hb (ENNReal.rpow_ne_top_of_nonneg (by positivity) hd))

theorem scalar_root {a γ p q : ℝ} (ha : 1 < a) (hp : 1 ≤ p) (hq : 0 < q)
    (hqa : q ≤ a*p) {B D m : ℝ≥0∞} {A : Ω → ℝ≥0∞} (hm : Measurable A)
    (hA : (∫⁻ ω, A ω ^ p ∂P) ≤ D * (1 + m^(a*γ*p))) :
    (B * ∫⁻ ω, A ω ^ (q/a) ∂P) ^ (1/q : ℝ) ≤
      rootC a p q B D * (1 + m^γ) := by
  have ha0 := zero_lt_one.trans ha
  have hp0 := zero_lt_one.trans_le hp
  have hq0 : 0 < q/(a*p) := by positivity
  have h := prob_power (P:=P) hq0 ((div_le_one (by positivity)).mpr hqa) (hm.pow_const p)
  simp_rw [← ENNReal.rpow_mul,show p*(q/(a*p))=q/a by field_simp] at h
  have he : 1+m^(a*γ*p) ≤ (1+m^γ)^(a*p) := by
    simpa only [ENNReal.one_rpow,← ENNReal.rpow_mul,show γ*(a*p)=a*γ*p by ring] using
      ENNReal.add_rpow_le_rpow_add (1:ℝ≥0∞) (m^γ) (one_le_mul_of_one_le_of_one_le ha.le hp)
  have h' := h.trans (ENNReal.rpow_le_rpow (hA.trans (mul_le_mul_right he D)) hq0.le)
  apply (ENNReal.rpow_le_rpow (mul_le_mul_right h' B) (by positivity : 0 ≤ 1/q)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg D _ hq0.le,← ENNReal.rpow_mul,
    show a*p*(q/(a*p))=q by field_simp,← mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/q),← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  rfl

theorem norm_from_clock {a γ p q b d : ℝ} (ha : 1 < a) (hp : 1 ≤ p) (hq : 0 < q)
    (hqa : q ≤ a*p) (hb : 0 ≤ b) (hg : 0 < γ) (hd : 0 < d)
    {B D : ℝ≥0∞} (hB : B ≠ ⊤) (hD : D ≠ ⊤)
    {A : Ω → ℝ≥0∞} (hm : Measurable A)
    (hA : (∫⁻ ω, A ω ^ p ∂P) ≤ D * (1 + ENNReal.ofReal b ^ (a*γ*p)))
    {Z : Ω → ℝ} (hz : AEStronglyMeasurable Z P)
    (hn : (∫⁻ ω, ‖Z ω‖ₑ ^ q ∂P) ≤ B * ∫⁻ ω, (ENNReal.ofReal d ^ a * A ω) ^ (q/a) ∂P) :
    eLpNorm (fun ω => Z ω/d) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((rootC a p q B D).toReal * (1 + b^γ)) := by
  have ha0 := zero_lt_one.trans ha
  have h0 := rootC_finite ha0 (zero_lt_one.trans_le hp) hq hB hD
  have hf := ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.ofReal_ne_top (r:=d))
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ q/a),← ENNReal.rpow_mul,
    mul_div_cancel₀ _ ha0.ne'] at hn
  rw [lintegral_const_mul' _ _ hf,mul_left_comm] at hn
  have he : (fun ω => Z ω/d) = d⁻¹ • Z := by ext; simp [div_eq_mul_inv,mul_comm]
  rw [he,eLpNorm_const_smul, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hz, ENNReal.toReal_ofReal hq.le]
  apply (mul_le_mul_right (ENNReal.rpow_le_rpow hn (by positivity : 0 ≤ 1/q)) _).trans
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne',ENNReal.rpow_one,← mul_assoc, Real.eNorm_of_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hd.ne',ENNReal.ofReal_one,one_mul,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h0,
    ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,← ENNReal.ofReal_rpow_of_nonneg hb hg.le]
  exact scalar_root ha hp hq hqa hm hA
end G17Closed.Weighted
