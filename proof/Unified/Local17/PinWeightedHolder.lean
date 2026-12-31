/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Weighted/Holder.lean. -/
import Unified.Local17.PinWeightedDeterministic
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Weighted

def exponent (a j : ℝ) := (a-j) * (2/(2-j))
def holderC (a j : ℝ) := ENNReal.ofReal (bracket (exponent a j)) ^ (1/(2/(2-j)) : ℝ)
def cost (a j x : ℝ) (u : ℝ × ℝ → ℝ≥0) (p : ℝ × ℝ) :=
  ENNReal.ofReal (w x p)^a * (u p : ℝ≥0∞)^j
def clock (a j x : ℝ) (u : ℝ × ℝ → ℝ≥0) (S : Set (ℝ × ℝ)) :=
  ∫⁻ p in S, cost a j x u p ∂unitBox

theorem holderC_finite {a j : ℝ} (hj : j < 2) : holderC a j ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by have := sub_pos.mpr hj; positivity) ENNReal.ofReal_ne_top

theorem clock_holder {a j x : ℝ} (ha : a ≤ 2) (hj : 0 < j) (hja : j < a)
    {u : ℝ × ℝ → ℝ≥0} (S : Set (ℝ × ℝ)) {U : ℝ × ℝ → ℝ≥0∞} (hm : Measurable U)
    (h : ∀ᵐ p ∂unitBox.restrict S, ENNReal.ofReal (w x p) * (u p : ℝ≥0∞) ≤ U p) :
    clock a j x u S ≤ l2 U ^ j * holderC a j := by
  have hj2 := hja.trans_le ha
  have hp : 0 < 2-j := sub_pos.mpr hj2
  have hq := sub_pos.mpr hja
  have hpair : Real.HolderConjugate (2/j) (2/(2-j)) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hj).mpr hj2,by field_simp; ring⟩
  let B := fun p => ENNReal.ofReal (w x p)^(a-j)
  have hb : Measurable B := (measurable_w x).ennreal_ofReal.pow_const _
  have he : 0 < exponent a j := by unfold exponent; positivity
  have he' : exponent a j ≤ 2 := by
    unfold exponent
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith
  unfold clock
  trans ∫⁻ p, ((fun p => U p ^ j) * B) p ∂unitBox
  · apply le_trans _ (lintegral_mono' (Measure.restrict_le_self (s:=S)) le_rfl)
    apply lintegral_mono_ae
    filter_upwards [h] with p hh
    simp only [Pi.mul_apply,cost,B]
    apply le_trans _ (mul_le_mul_left (ENNReal.rpow_le_rpow hh hj.le) _)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hj.le, mul_right_comm,← ENNReal.rpow_add_of_nonneg _ _ hj.le hq.le,
      add_sub_cancel]
  · apply (ENNReal.lintegral_mul_le_Lp_mul_Lq unitBox hpair (hm.pow_const j).aemeasurable hb.aemeasurable).trans_eq
    unfold B l2 holderC
    simp_rw [← ENNReal.rpow_mul, show j*(2/j) = 2 by field_simp,show 1/(2/j) = 1/2*j by field_simp,
      show (a-j)*(2/(2-j)) = exponent a j from rfl, weight_integral he he' x]

theorem stopped_bound {a j x : ℝ} (ha : a ≤ 2) (hj : 0 < j) (hja : j < a)
    (μ : FiniteMeasure ℝ) {u : ℝ × ℝ → ℝ≥0} (S : Set (ℝ × ℝ)) {Z : ℝ × ℝ → ℝ≥0∞}
    (hz : Measurable Z)
    (h : ∀ᵐ p ∂unitBox.restrict S, ENNReal.ofReal (w x p) * (u p : ℝ≥0∞) ≤ initial μ x p + Z p) :
    clock a j x u S ≤
      (bridgeC * ENNReal.ofReal (HeatStart.evolve μ 1 x) + l2 Z)^j * holderC a j := by
  have h₁ := ENNReal.lintegral_Lp_add_le (μ:=unitBox) (measurable_initial μ x).aemeasurable hz.aemeasurable
    (by norm_num : (1:ℝ) ≤ 2)
  apply (clock_holder ha hj hja S ((measurable_initial μ x).add hz) h).trans
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (h₁.trans (add_le_add (initial_bound μ x) le_rfl)) hj.le) _
end G17Closed.Weighted
