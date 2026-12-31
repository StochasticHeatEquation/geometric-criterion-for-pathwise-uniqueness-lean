import Unified.RegularBase

/-! Deterministic perturbation and scaling of localized moments. Neither
integrand needs to be measurable for the lower-integral comparisons. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Unified.Regular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma perturb_point {j q L : ℝ} (hj : 0 < j) (hjq : j ≤ q) (hL : 0 ≤ L)
    {v w : ℝ} (hw : |w| ≤ L) :
    ENNReal.ofReal |v| ^ j ≤ ENNReal.ofReal (1+L) ^ j *
      (1 + ENNReal.ofReal |v - w| ^ q) := by
  have hv : |v| ≤ |v-w| + L := by
    simpa using (abs_add_le (v-w) w).trans (add_le_add_right hw _)
  rcases le_total |v-w| 1 with ha|ha
  · exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (hv.trans (add_le_add_left ha L))) hj.le).trans
        (le_mul_of_one_le_right' le_self_add)
  have hh : |v| ≤ (1+L)*|v-w| := by nlinarith
  have hm := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hh) hj.le
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1+L),ENNReal.mul_rpow_of_nonneg _ _ hj.le] at hm
  have hb : 1 ≤ ENNReal.ofReal |v-w| := by simpa using ENNReal.ofReal_le_ofReal ha
  exact hm.trans (mul_le_mul_right ((ENNReal.rpow_le_rpow_of_exponent_le hb hjq).trans
    le_add_self) _)

theorem perturb [IsProbabilityMeasure P] {j q L : ℝ} {C : ℝ≥0∞}
    (hj : 0 < j) (hjq : j ≤ q) (hC : C < ∞) (hL : 0 ≤ L) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ (v w : Ω → ℝ) (S : Set Ω) (Z : ℝ≥0∞),
      MeasurableSet S → (∀ ω ∈ S, |w ω| ≤ L) →
      (∫⁻ ω in S, ENNReal.ofReal |v ω - w ω| ^ q ∂P) ≤ C * (1 + Z) →
      (∫⁻ ω in S, ENNReal.ofReal |v ω| ^ j ∂P) ≤ B * (1 + Z) := by
  let A := ENNReal.ofReal (1+L) ^ j
  have ha : A < ∞ := by
    unfold A
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hj.le]
    exact ENNReal.ofReal_lt_top
  refine ⟨A * (1+C),ENNReal.mul_lt_top ha (by finiteness),?_⟩
  intro v w S Z hs hw hz
  refine le_trans (b:=∫⁻ ω in S, A * (1 + ENNReal.ofReal |v ω - w ω| ^ q) ∂P)
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem hs] with ω hω
    exact perturb_point hj hjq hL (hw ω hω)
  rw [lintegral_const_mul' _ _ ha.ne,lintegral_add_left measurable_const,
    setLIntegral_const,one_mul,mul_assoc,add_mul,one_mul]
  exact mul_le_mul_right (add_le_add (prob_le_one.trans le_self_add) hz) _

theorem rescale {q d H : ℝ} (v : Ω → ℝ) (hd : 0 < d) (hq : 0 < q) (hH : 0 < H) :
    (∫⁻ ω, ENNReal.ofReal |v ω| ^ q ∂P) =
      (∫⁻ ω, ENNReal.ofReal |v ω / d^H| ^ q ∂P) * ENNReal.ofReal d ^ (H*q) := by
  have hp := Real.rpow_pos_of_pos hd H
  rw [ENNReal.ofReal_rpow_of_nonneg hd.le (mul_pos hH hq).le,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro ω
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le,
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_mul hd.le,
    ← Real.mul_rpow (abs_nonneg _) hp.le,abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne']

end Unified.Regular
