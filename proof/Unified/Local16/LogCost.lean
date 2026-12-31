import Unified.Local16.SmallJump
import Unified.ClockTail

/-! The two positive constants for log mass under the biased mark law. -/
open MeasureTheory Set Filter Unified.Stable Real
open scoped ENNReal
noncomputable section
namespace Unified.Local16

variable (a : Index) {z : ℝ}

def logDrift (z : ℝ) := (1+z) * log (1+z) - z
def logSquare (z : ℝ) := (1+z) * log (1+z) ^ 2

theorem marks_pos : ∀ᵐ z ∂marks a, 0 < z := by
  unfold marks
  exact (ae_restrict_mem measurableSet_Ioi).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

theorem logDrift_pos (hz : 0 < z) : 0 < logDrift z := by
  have hx : 1 < 1 + z := by linarith
  have hp := zero_lt_one.trans hx
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hp) (inv_ne_one.mpr hx.ne')
  rw [Real.log_inv] at h
  have he := mul_lt_mul_of_pos_left h hp
  rw [mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at he
  unfold logDrift
  linarith

theorem logDrift_le (hz : 0 < z) : logDrift z ≤ logSquare z := by
  have hp : 0 < log (1+z) := Real.log_pos (by linarith)
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+z by positivity)
  have he : z < (1+z) * log (1+z) := sub_pos.mp (logDrift_pos hz)
  have hk := mul_lt_mul_of_pos_right he hp
  unfold logDrift logSquare
  linarith

theorem logSquare_small (hz : z ∈ Ioc (0:ℝ) 1) : logSquare z ≤ 2 * z ^ 2 := by
  have hp : 0 < z := hz.1
  have h : log (1+z) ≤ z := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1+z by positivity)
  exact mul_le_mul (by linarith [hz.2] : 1+z ≤ 2)
    (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h 2) (sq_nonneg _) (by norm_num)

theorem logSquare_large {ε : ℝ} (he : 0 < ε) (hz : 1 < z) :
    logSquare z ≤ ((2:ℝ) ^ (ε*2+1) / ε^2) * z ^ (ε*2+1) := by
  have hp : 0 < z := zero_lt_one.trans hz
  have hx : 0 < 1 + z := by positivity
  have h := Real.log_le_rpow_div hx.le he
  calc
    _ ≤ (1+z) * ((1+z)^ε / ε)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h 2) hx.le
    _ = (1+z) ^ (ε*2+1) / ε^2 := by
      rw [Real.rpow_add_one hx.ne',Real.rpow_mul hx.le,Real.rpow_two,div_pow]
      ring
    _ ≤ (2*z) ^ (ε*2+1) / ε^2 := by
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hx.le (by linarith)
        (by positivity)) (sq_nonneg _)
    _ = _ := by rw [Real.mul_rpow (by norm_num) hp.le]; ring

theorem logSquare_integrable : Integrable logSquare (marks a) := by
  have hm : Measurable logSquare := by unfold logSquare; fun_prop
  let ε := (a.val-1)/4
  have he : 0 < ε := by unfold ε; linarith [a.property.1]
  have hl : ε*2+1 < a.val := by unfold ε; linarith [a.property.1]
  have h : IntegrableOn logSquare (Ioi 0) (marks a) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),integrableOn_union]
    constructor
    · refine ((smallMoment_integrable a zero_lt_one).const_mul (2:ℝ)).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      rw [Real.norm_of_nonneg ((logDrift_pos hz.1).le.trans (logDrift_le hz.1))]
      exact logSquare_small hz
    · refine (((large_moment_iff a _ zero_lt_one).mpr hl).const_mul
        ((2:ℝ) ^ (ε*2+1) / ε^2)).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hp : 0 < z := zero_lt_one.trans (show 1 < z from hz)
      rw [Real.norm_of_nonneg ((logDrift_pos hp).le.trans (logDrift_le hp))]
      exact logSquare_large he hz
  unfold IntegrableOn at h
  rwa [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z ∂marks a, z ∈ Ioi 0 from marks_pos a)] at h

theorem logDrift_integrable : Integrable logDrift (marks a) := by
  have hm : Measurable logDrift := by unfold logDrift; fun_prop
  refine (logSquare_integrable a).mono' hm.aestronglyMeasurable ?_
  filter_upwards [marks_pos a] with z hz
  rw [Real.norm_of_nonneg (logDrift_pos hz).le]
  exact logDrift_le hz

def c₁ (a : Index) := ∫ z, logDrift z ∂marks a
def c₂ (a : Index) := ∫ z, logSquare z ∂marks a

theorem log_constants : 0 < c₁ a ∧ c₁ a ≤ c₂ a := by
  constructor
  · refine (integral_pos_iff_support_of_nonneg_ae
      ((marks_pos a).mono fun z h => (logDrift_pos h).le) (logDrift_integrable a)).mpr ?_
    have hp : 0 < marks a (Ioi 1) := by
      rw [marks_above a zero_lt_one]
      exact ENNReal.ofReal_pos.mpr (tailConstant_pos a zero_lt_one)
    exact hp.trans_le (measure_mono (fun _ h => (logDrift_pos (zero_lt_one.trans h)).ne'))
  · exact integral_mono_ae (logDrift_integrable a) (logSquare_integrable a)
      ((marks_pos a).mono fun _ h => logDrift_le h)

end Unified.Local16
