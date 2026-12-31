import L14Increment.StableMarks
import L14Increment.Exponent

/-! The mixed compensator vanishes with the stable lower cutoff. For
the Gaussian endpoint a bounded Pareto layer has exact second moment 2
and maximal mark 1/k. Its mixed compensator is O(1/log k). -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {d p q A B α γ σ : ℝ}

variable {k : ℝ}

def whiteScale (k : ℝ) := (1/k)^2
def whiteRate (k : ℝ) := 1 / ((whiteScale k)^2 * Real.log k)
def whiteMark (k : ℝ) := lower 2 (whiteScale k)

theorem whiteScale_pos (hk : 1 < k) : 0 < whiteScale k := by
  have := zero_lt_one.trans hk
  unfold whiteScale
  positivity

theorem whiteScale_lt (hk : 1 < k) : whiteScale k < 1 := by
  have p := zero_lt_one.trans hk
  exact pow_lt_one₀ (by positivity : 0 ≤ 1/k) ((div_lt_one p).mpr hk) (by decide : 2 ≠ 0)

theorem whiteRate_pos (hk : 1 < k) : 0 < whiteRate k :=
  one_div_pos.mpr (mul_pos (sq_pos_of_pos (whiteScale_pos hk)) (Real.log_pos hk))

theorem whiteMark_bounds (hk : 1 < k) (hq : q ∈ Icc (whiteScale k) 1) :
    0 ≤ whiteMark k q ∧ whiteMark k q ≤ 1/k := by
  have e := whiteScale_pos hk
  have pk := zero_lt_one.trans hk
  have pq := e.trans_le hq.1
  refine ⟨mul_nonneg e.le (Real.rpow_nonneg pq.le _),?_⟩
  apply (lower_le_iff (by norm_num : (0:ℝ)<2) e pq (by positivity : 0 < 1/k)).mpr
  rw [fraction,show whiteScale k / (1/k) = 1/k by unfold whiteScale; field_simp,
    Real.rpow_two]
  exact hq.1

theorem whiteVariance (hk : 1 < k) :
    (∫ q, (whiteMark k q)^2 ∂(ENNReal.ofReal (whiteRate k) • quantiles (whiteScale k))) = 2 := by
  have pk := zero_lt_one.trans hk
  have pd := whiteScale_pos hk
  have dl := (whiteScale_lt hk).le
  have e : ∀ᵐ q ∂quantiles (whiteScale k), whiteMark k q ^ 2 = (whiteScale k)^2 * q⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have pq := pd.trans hq.1
    rw [whiteMark,lower,mul_pow,tail,← Real.rpow_two (q^_),← Real.rpow_mul pq.le,
      show (-(2:ℝ)⁻¹)*2 = -1 by norm_num,Real.rpow_neg_one]
  rw [integral_smul_measure,ENNReal.toReal_ofReal (whiteRate_pos hk).le,smul_eq_mul,
    integral_congr_ae e,integral_const_mul,quantiles,← intervalIntegral.integral_of_le dl,
    integral_inv (by rw [uIcc_of_le dl]; exact fun h => pd.not_ge h.1),
    Real.log_div one_ne_zero pd.ne',Real.log_one,whiteRate]
  have hp := Real.log_pos hk
  have v : Real.log (whiteScale k) = 2 * (-Real.log k) := by
    rw [whiteScale,Real.log_pow,one_div,Real.log_inv]
    norm_num
  rw [v]
  field_simp
  ring

theorem stable_scale (a : Stable.Index) (hk : 0 < k) :
    rate a (1/k) * (1/k)^2 =
      (Stable.coefficient a / a.val) * k^(-(2-a.val)) := by
  have p := zero_lt_one.trans a.property.1
  rw [Real.rpow_neg hk.le, Real.rpow_sub hk,Real.rpow_two,rate,
    Real.div_rpow zero_le_one hk.le,Real.one_rpow]
  field_simp

theorem stable_error_zero (a : Stable.Index) :
    Tendsto (fun n : ℕ => rate a (1/n) * (1/(n:ℝ))^2) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr a.property.2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t := h.const_mul (Stable.coefficient a / a.val)
  rw [mul_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (stable_scale a (by exact_mod_cast hn : (0:ℝ) < n)).symm

theorem white_scale (hk : 1 < k) :
    whiteRate k * (whiteScale k)^2 = 1 / Real.log k := by
  have := whiteScale_pos hk
  have := Real.log_pos hk
  unfold whiteRate
  field_simp

theorem white_error_zero :
    Tendsto (fun n : ℕ => whiteRate n * (whiteScale n)^2) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  exact (white_scale (by exact_mod_cast hn : (1:ℝ) < n)).symm

theorem mixed_bound (ha : 1 < α) (hd : 0 < d) (h1 : d ≤ 1)
    (hs : 0 ≤ σ) (hb : 0 ≤ B) (l : B ≤ A) {r : ℝ} (hr : 0 ≤ r) :
    (∫ q, defect α d σ A B q ∂(ENNReal.ofReal r • quantiles d)) ∈
      Icc 0 (r * σ^2 * A^2 * factor α) := by
  have h := (defect_int ha hd h1 hs hb l).2
  rw [integral_smul_measure,ENNReal.toReal_ofReal hr,smul_eq_mul]
  refine ⟨mul_nonneg hr h.1, (mul_le_mul_of_nonneg_left h.2 hr).trans_eq ?_⟩
  ring

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.whiteMark_bounds
#print axioms SHEUnified.L14Increment.whiteVariance
#print axioms SHEUnified.L14Increment.stable_error_zero
#print axioms SHEUnified.L14Increment.white_error_zero
#print axioms SHEUnified.L14Increment.mixed_bound
