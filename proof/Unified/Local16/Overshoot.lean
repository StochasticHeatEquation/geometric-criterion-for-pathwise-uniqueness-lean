import Unified.Local16.Homogeneous
import Unified.ClockTail

/-! Tail rate of positive log jumps under the mass compensator.
This concerns the mark integral, before any first-passage argument. -/
open MeasureTheory Real Set Filter Unified.Stable
open scoped ENNReal
noncomputable section
namespace Unified.Local16

variable (a : Index) {r b w : ℝ}

theorem first_above (hr : 0 < r) :
    (∫ z in Ioi r, z ∂marks a) = coefficient a / (a.val-1) * r ^ (1-a.val) := by
  have hp : -a.val < -1 := neg_lt_neg a.property.1
  rw [marks,restrict_withDensity measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi hr.le),
    integral_withDensity_eq_integral_toReal_smul (measurable_density a).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z in Ioi r, coefficient a * z ^ (-a.val) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      have h := hr.trans hz
      rw [ENNReal.toReal_ofReal (density_pos a h).le,smul_eq_mul,density,mul_assoc,
        ← Real.rpow_add_one h.ne',show -1 - a.val + 1 = -a.val by ring]
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hr,
        show -a.val + 1 = 1-a.val by ring,show 1-a.val = -(a.val-1) by ring,div_neg]
      ring

def logRate (a : Index) (b : ℝ) :=
  coefficient a / a.val * (exp b - 1) ^ (-a.val) +
    coefficient a / (a.val-1) * (exp b - 1) ^ (1-a.val)

theorem tilted_above (hb : 0 < b) :
    (∫⁻ z in Ioi (exp b - 1), ENNReal.ofReal (1 + z) ∂marks a) = ENNReal.ofReal (logRate a b) := by
  have hr : 0 < exp b - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hb)
  have he : (∫⁻ z in Ioi (exp b - 1), ENNReal.ofReal (1 + z) ∂marks a) =
      ∫⁻ z in Ioi (exp b - 1), 1 + ENNReal.ofReal z ∂marks a := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro z hz
    change ENNReal.ofReal (1+z) = 1 + ENNReal.ofReal z
    rw [ENNReal.ofReal_add zero_le_one (hr.trans hz).le,ENNReal.ofReal_one]
  have hn : 0 ≤ᵐ[(marks a).restrict (Ioi (exp b - 1))] fun z => z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ h => (hr.trans h).le
  rw [he,lintegral_add_left measurable_const,setLIntegral_const,one_mul,marks_above a hr,
    ← ofReal_integral_eq_lintegral_ofReal (large_first a hr) hn,first_above a hr,
    ← ENNReal.ofReal_add (show 0 ≤ coefficient a / (a.val * (exp b - 1)^a.val) from
      div_nonneg (coefficient_pos a).le (mul_pos (zero_lt_one.trans a.property.1)
        (Real.rpow_pos_of_pos hr _)).le)
      (mul_nonneg (div_pos (coefficient_pos a) (sub_pos.mpr a.property.1)).le
        (Real.rpow_nonneg hr.le _)),logRate,Real.rpow_neg hr.le]
  congr 1
  ring

theorem relative_log_rate (hb : 0 < b) (hr : 0 ≤ r) :
    (∫⁻ z in {z : ℝ | b < log (1 + r*z)}, ENNReal.ofReal (1 + r*z) ∂marks a) =
      ENNReal.ofReal (r ^ a.val) * ENNReal.ofReal (logRate a b) := by
  let f := fun z : ℝ => ENNReal.ofReal (1 + z)
  let B := Ioi (exp b - 1)
  have hf : Measurable f := (measurable_const.add measurable_id).ennreal_ofReal
  have hB : MeasurableSet B := measurableSet_Ioi
  have h₀ : B.indicator f 0 = 0 :=
    indicator_of_notMem (not_lt.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb)).le) _
  rw [← tilted_above a hb,← lintegral_indicator hB,← marks_scale a (hf.indicator hB) h₀ hr,
    ← lintegral_indicator (show MeasurableSet {z : ℝ | b < log (1 + r*z)} from
      measurableSet_lt measurable_const (show Measurable (fun z : ℝ => log (1 + r*z)) by fun_prop))]
  apply lintegral_congr_ae
  have hz : ∀ᵐ z ∂marks a, 0 < z := by
    unfold marks
    exact (ae_restrict_mem measurableSet_Ioi).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hz] with z h
  have he : b < log (1 + r*z) ↔ r*z ∈ B := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    change exp b < 1 + r*z ↔ exp b - 1 < r*z
    constructor <;> intro e <;> linarith
  simp only [indicator,mem_ofPred_eq,he,f]

theorem logRate_decay (hb : 0 < b) (hw : 0 ≤ w) :
    logRate a (b+w) ≤ exp (-(a.val-1)*w) * logRate a b := by
  have hx : 0 < exp b - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hb)
  have hy : exp w * (exp b - 1) ≤ exp (b+w) - 1 := by
    rw [Real.exp_add]
    linarith [Real.one_le_exp_iff.mpr hw]
  have h (p : ℝ) (hp : p ≤ 1-a.val) (C : ℝ) (hc : 0 ≤ C) :
      C * (exp (b+w) - 1)^p ≤ exp (-(a.val-1)*w) * (C * (exp b - 1)^p) := by
    have h₁ := Real.rpow_le_rpow_of_nonpos (mul_pos (exp_pos _) hx) hy
      (hp.trans (sub_nonpos.mpr a.property.1.le))
    rw [Real.mul_rpow (exp_pos _).le hx.le,← Real.exp_mul] at h₁
    have h₂ : exp (w*p) ≤ exp (-(a.val-1)*w) := by
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left hp hw]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h₁.trans
      (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hx.le _))) hc
  rw [logRate,logRate,mul_add]
  exact add_le_add (h _ (by linarith) _ (div_pos (coefficient_pos a)
    (zero_lt_one.trans a.property.1)).le)
    (h _ le_rfl _ (div_pos (coefficient_pos a) (sub_pos.mpr a.property.1)).le)

end Unified.Local16
