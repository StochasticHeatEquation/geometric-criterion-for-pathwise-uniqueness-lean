import Unified.Local16.WeakBiasedPrefixActual
import SheTheorem.HeatKernel

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16

theorem heatKernel_compare_two {t T : ℝ} (ht : 0 < t) (hT : t ≤ T) (h : T ≤ 4*t) (x : ℝ) :
    heatKernel t x ≤ 2*heatKernel T x := by
  rw [heatKernel,heatKernel,if_pos ht,if_pos (ht.trans_le hT)]
  have p : 0 < sqrt (2*Real.pi*t) := Real.sqrt_pos.mpr (by positivity)
  have hTp := ht.trans_le hT
  have q : 0 < sqrt (2*Real.pi*T) := Real.sqrt_pos.mpr (by positivity)
  have hs : sqrt (2*Real.pi*T) ≤ 2*sqrt (2*Real.pi*t) := by
    have h' : 2*Real.pi*T ≤ 4*(2*Real.pi*t) := by nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*Real.pi by positivity)]
    have e := Real.sqrt_le_sqrt h'
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)),show sqrt (4:ℝ) = 2 by norm_num] at e
    exact e
  have he : exp (-(x^2)/(2*t)) ≤ exp (-(x^2)/(2*T)) := by
    apply Real.exp_le_exp.mpr
    have h' := div_le_div_of_nonneg_left (sq_nonneg x) (show 0 < 2*t by positivity) (by linarith : 2*t ≤ 2*T)
    rw [neg_div,neg_div]
    linarith
  have hi : (sqrt (2*Real.pi*t))⁻¹ ≤ 2*(sqrt (2*Real.pi*T))⁻¹ := by
    rw [← one_div,← one_div,mul_one_div]
    exact (div_le_div_iff₀ p q).mpr (by simpa [one_mul,mul_comm] using hs)
  exact (mul_le_mul hi he (exp_pos _).le (by positivity)).trans_eq (by ring)

def heatPair (μ : FiniteMeasure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (heatKernel t (-y)) ∂(μ : Measure ℝ)

def biasLowHeight {Ω : Type*} (Y : Paths.Process Ω) (J : ℕ) (k : ℝ) (i : ℕ) (v : ℝ≥0) (w : Ω) : ℝ :=
  ((prefixScale i : ℝ)^(-k))*(heatPair (Y v w) (32*(prefixScale i : ℝ)+(prefixTime J i : ℝ)-(v:ℝ))).toReal

theorem prefixTime_le_scale (J i : ℕ) : prefixTime J i ≤ prefixScale i := tsub_le_self

theorem heatPair_compare (μ : FiniteMeasure ℝ) {t T : ℝ}
    (ht : 0 < t) (hT : t ≤ T) (h : T ≤ 4*t) : heatPair μ t ≤ 2*heatPair μ T := by
  unfold heatPair
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono
  intro y
  change ENNReal.ofReal (heatKernel t (-y)) ≤ 2*ENNReal.ofReal (heatKernel T (-y))
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (heatKernel_compare_two ht hT h (-y))

theorem biasLowHeight_initial {Ω : Type*} {Y : Paths.Process Ω} {J i : ℕ} {w : Ω}
    {μ : FiniteMeasure ℝ} {k C : ℝ} (hy : Y 0 w = μ) (hC : 0 ≤ C)
    (heat : heatPair μ (100*(prefixScale i : ℝ)) ≤ ENNReal.ofReal (C*(prefixScale i : ℝ)^k)) :
    biasLowHeight Y J k i 0 w ≤ 2*C := by
  have ps : 0 < (prefixScale i : ℝ) := by exact_mod_cast prefixScale_pos i
  have pv : (prefixTime J i : ℝ) ≤ (prefixScale i : ℝ) := by exact_mod_cast prefixTime_le_scale J i
  have pn : 0 ≤ (prefixTime J i : ℝ) := by positivity
  have hc := heatPair_compare μ (t := 32*(prefixScale i : ℝ)+prefixTime J i) (T := 100*(prefixScale i : ℝ))
    (by positivity) (by linarith) (by linarith)
  have bound := hc.trans (mul_le_mul_right heat 2)
  have he : (2:ℝ≥0∞)*ENNReal.ofReal (C*(prefixScale i : ℝ)^k) = ENNReal.ofReal (2*(C*(prefixScale i : ℝ)^k)) := by rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]; simp
  rw [he] at bound
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  unfold biasLowHeight
  rw [hy,NNReal.coe_zero,sub_zero]
  calc
    _ ≤ (prefixScale i : ℝ)^(-k)*(2*(C*(prefixScale i : ℝ)^k)) := mul_le_mul_of_nonneg_left hreal (Real.rpow_nonneg ps.le _)
    _ = 2*C := by
      calc
        _ = (2*C)*((prefixScale i : ℝ)^(-k)*(prefixScale i : ℝ)^k) := by ring
        _ = _ := by rw [← Real.rpow_add ps,neg_add_cancel,Real.rpow_zero,mul_one]

end Unified.Local16
#print axioms Unified.Local16.biasLowHeight_initial
