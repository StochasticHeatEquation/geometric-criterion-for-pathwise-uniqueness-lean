import Unified.Local17.WindowTail

/-! The principal weight needs one wide first moment and only a fixed
narrow lower-tail probability. No second moment of the weight is used. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

private theorem young_ratio {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    y ^ (1/4:ℝ) * z^8 ≤ 1 + y + z^16 := by
  have e : (y ^ (1/4:ℝ))^4 = y := by
    rw [← Real.rpow_mul_natCast hy]
    norm_num
  have a : (y ^ (1/4:ℝ))^2 ≤ 1 + y := by
    nlinarith [sq_nonneg ((y ^ (1/4:ℝ))^2-1)]
  nlinarith [sq_nonneg (y ^ (1/4:ℝ) - z^8),pow_nonneg hz 16]

private theorem wide_ratio {μ : State} (ν : FM) :
    wide ν = wide μ.val * ((moment ν 128 / Y μ) ^ (1/4:ℝ) *
      ((1+Z μ)/(1+moment ν 1))^8) := by
  have h := yp μ
  have z := zn μ
  have p := tail_nonneg ν 1
  have y := tail_nonneg ν 128
  have t := Real.rpow_pos_of_pos h (1/4)
  unfold wide
  change _ = (Y μ ^ (1/4:ℝ) * (1 + Z μ)^(-8:ℝ)) * _
  rw [Real.div_rpow y h.le,Real.rpow_neg (by positivity : 0 ≤ 1+moment ν 1),
    Real.rpow_neg (by positivity : 0 ≤ 1+Z μ),show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,Real.rpow_natCast,div_pow]
  field_simp

theorem wide_price {D : ℝ} (hd : 1 ≤ D) (μ : State) (ν : FM) :
    wide ν ≤ wide μ.val * (1 + moment ν 128 / Y μ + (4*D)^16 +
      (1+Z μ)^16 * (narrowTail (Z μ/(2*D))).indicator (1 : FM → ℝ) ν) := by
  have d : 0 < D := zero_lt_one.trans_le hd
  have z := zn μ
  have p := tail_nonneg ν 1
  have h := div_nonneg (tail_nonneg ν 128) (yp μ).le
  have q : 0 ≤ (1+Z μ)/(1+moment ν 1) := by positivity
  have v : 0 ≤ wide μ.val := by
    rw [← restore_V,restoreZero_val]
    exact (weight_pos yp zn (1/4) 8 μ).le
  rw [wide_ratio (μ := μ) ν]
  apply mul_le_mul_of_nonneg_left _ v
  refine (young_ratio h q).trans ?_
  rw [add_assoc (1 + _)]
  apply add_le_add le_rfl
  by_cases small : ν ∈ narrowTail (Z μ/(2*D))
  · rw [indicator_of_mem small,Pi.one_apply,mul_one]
    exact (pow_le_pow_left₀ q (div_le_self (by positivity : 0 ≤ 1+Z μ)
      (le_add_of_nonneg_right p)) 16).trans (le_add_of_nonneg_left (by positivity))
  · rw [indicator_of_notMem small,mul_zero,add_zero]
    have e : Z μ/(2*D)/2 < moment ν 1 := lt_of_not_ge small
    have u := (div_lt_iff₀ (by positivity : 0 < 2*D)).mp
      ((div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mp e)
    exact pow_le_pow_left₀ q ((div_le_iff₀ (by positivity : 0 < 1+moment ν 1)).mpr
      (by linarith)) 16

theorem wide_expectation {p : Measure FM} [IsProbabilityMeasure p] {D C : ℝ}
    (hd : 1 ≤ D) (μ : State) (iv : Integrable wide p)
    (iy : Integrable (fun ν => moment ν 128) p)
    (mean : (∫ ν, moment ν 128 ∂p) ≤ D * Real.sqrt 128 * Y μ)
    (tail : (1+Z μ)^16 * p.real (narrowTail (Z μ/(2*D))) ≤ C) :
    (∫ ν, wide ν ∂p) ≤ (1 + D * Real.sqrt 128 + (4*D)^16 + C) * wide μ.val := by
  let A := narrowTail (Z μ/(2*D))
  have i : Integrable (A.indicator (1 : FM → ℝ)) p :=
    (integrable_const (1:ℝ)).indicator (tail_meas _)
  have j : Integrable (fun ν => 1 + moment ν 128 / Y μ) p :=
    (integrable_const (μ := p) (1:ℝ)).add (iy.div_const (Y μ))
  have k : Integrable (fun ν => 1 + moment ν 128 / Y μ + (4*D)^16) p :=
    j.add (integrable_const ((4*D)^16))
  have l := i.const_mul ((1+Z μ)^16)
  refine (integral_mono iv ((k.add l).const_mul (wide μ.val)) (wide_price hd μ)).trans ?_
  change (∫ ν, wide μ.val * (1 + moment ν 128 / Y μ + (4*D)^16 +
    (1+Z μ)^16 * A.indicator (1 : FM → ℝ) ν) ∂p) ≤ _
  rw [integral_const_mul,integral_add k l,integral_add j (integrable_const _),
    integral_add (integrable_const _) (iy.div_const _),integral_div,integral_const_mul,
    integral_indicator_one (show MeasurableSet A from tail_meas _),integral_const,integral_const,probReal_univ,
    one_smul,one_smul,mul_comm (wide μ.val)]
  have v : 0 ≤ wide μ.val := by
    rw [← restore_V,restoreZero_val]
    exact (weight_pos yp zn (1/4) 8 μ).le
  exact mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add (add_le_add le_rfl ((div_le_iff₀ (yp μ)).mpr mean)) le_rfl) tail) v

end Unified.Local17.Physical

#check Unified.Local17.Physical.wide_price
#print axioms Unified.Local17.Physical.wide_price
#check Unified.Local17.Physical.wide_expectation
#print axioms Unified.Local17.Physical.wide_expectation
