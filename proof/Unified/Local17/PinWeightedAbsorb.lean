/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Weighted/Absorb.lean. -/
import Unified.Local17.PinWeightedHolder
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Weighted

def absorbC (γ D E : ℝ) := 2 * D + (2 * E)^(1/(1-γ):ℝ)

theorem absorb {A D E y γ : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hy : 0 ≤ y) (hg : γ < 1) (h : A ≤ D*y + E*A^γ) :
    A ≤ absorbC γ D E * (1+y) := by
  have hp : 0 < 1-γ := sub_pos.mpr hg
  have ht : 0 ≤ (2*E)^(1/(1-γ):ℝ) := by positivity
  unfold absorbC
  by_cases hle : A ≤ 2*D*y
  · exact hle.trans (mul_le_mul (le_add_of_nonneg_right ht) (le_add_of_nonneg_left zero_le_one)
      hy (by positivity))
  have hap : 0 < A := lt_of_le_of_lt (by positivity) (lt_of_not_ge hle)
  have hpow : A^(1-γ) ≤ 2*E := by
    rw [Real.rpow_sub hap, Real.rpow_one, div_le_iff₀ (by positivity)]
    linarith
  have h' := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1/(1-γ))
  rw [← Real.rpow_mul ha, mul_one_div_cancel hp.ne',Real.rpow_one] at h'
  exact h'.trans ((le_add_of_nonneg_left (by positivity : 0 ≤ 2*D)).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hy)))

theorem absorb_en {A D E y : ℝ≥0∞} {γ : ℝ} (ha : A ≠ ⊤) (hd : D ≠ ⊤)
    (he : E ≠ ⊤) (hy : y ≠ ⊤) (hg : 0 < γ) (hg' : γ < 1)
    (h : A ≤ D*y + E*A^γ) :
    A ≤ ENNReal.ofReal (absorbC γ D.toReal E.toReal) * (1+y) := by
  have hd' := ENNReal.mul_ne_top hd hy
  have he' := ENNReal.mul_ne_top he (ENNReal.rpow_ne_top_of_nonneg hg.le ha)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd',he'⟩) h
  rw [ENNReal.toReal_add hd' he',ENNReal.toReal_mul,ENNReal.toReal_mul,← ENNReal.toReal_rpow] at hr
  have h' := ENNReal.ofReal_le_ofReal (absorb ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hg' hr)
  rwa [ENNReal.ofReal_toReal ha, ENNReal.ofReal_mul (by unfold absorbC; positivity),
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_one,ENNReal.ofReal_toReal hy] at h'

def multiplier (a j p : ℝ) := holderC a j ^ p * (2:ℝ≥0∞)^(j*p-1)
def constant (a j p : ℝ) (B : ℝ≥0∞) :=
  ENNReal.ofReal (absorbC (j/a) (multiplier a j p * bridgeC^(j*p)).toReal
    (multiplier a j p * B).toReal)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem stopped_moment {a j p : ℝ} (ha : a ≤ 2) (hj : 0 < j) (hja : j < a)
    (hp : 1 ≤ p) (hjp : 1 ≤ j*p) {m B : ℝ≥0∞} (hm : m ≠ ⊤) (hb : B ≠ ⊤)
    {A Z : Ω → ℝ≥0∞} (hA : Measurable A)
    (hfin : (∫⁻ ω, A ω ^ p ∂P) ≠ ⊤)
    (hpath : ∀ᵐ ω ∂P, A ω ≤ (bridgeC*m + Z ω)^j * holderC a j)
    (hnoise : (∫⁻ ω, Z ω ^ (j*p) ∂P) ≤ B * ∫⁻ ω, A ω ^ (j*p/a) ∂P) :
    (∫⁻ ω, A ω ^ p ∂P) ≤ constant a j p B * (1+m^(j*p)) := by
  have ha0 := hj.trans hja
  have hp0 := zero_lt_one.trans_le hp
  have hr : 0 < j/a := by positivity
  have hr' := (div_lt_one ha0).mpr hja
  have hM : multiplier a j p ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (holderC_finite (hja.trans_le ha)))
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hjp) (by norm_num))
  apply absorb_en hfin (ENNReal.mul_ne_top hM (ENNReal.rpow_ne_top_of_nonneg (by positivity) bridgeC_finite))
    (ENNReal.mul_ne_top hM hb) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hm) hr hr'
  have hprob := prob_power (P:=P) hr hr'.le (hA.pow_const p)
  simp_rw [← ENNReal.rpow_mul, show p*(j/a) = j*p/a by ring] at hprob
  have hn := hnoise.trans (mul_le_mul_right hprob B)
  rw [mul_assoc,mul_assoc (multiplier a j p) B,← mul_add]
  apply le_trans _ (mul_le_mul_right (add_le_add le_rfl hn) _)
  have hconst : (∫⁻ _ : Ω, bridgeC^(j*p)*m^(j*p) ∂P) = bridgeC^(j*p)*m^(j*p) := by simp
  conv_rhs => rw [← hconst, ← lintegral_add_left measurable_const, ← lintegral_const_mul' _ _ hM]
  apply lintegral_mono_ae
  filter_upwards [hpath] with ω hw
  apply (ENNReal.rpow_le_rpow hw hp0.le).trans
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,mul_comm]
  unfold multiplier
  rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hjp)]
  exact mul_le_mul_right (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hjp) _
end G17Closed.Weighted
