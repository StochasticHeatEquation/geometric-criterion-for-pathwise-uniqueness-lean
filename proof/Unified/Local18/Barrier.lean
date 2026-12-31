import Unified.Local18.FirstCrossing

/-! Explicit constants for the dyadic heat tests, t = 1.
d = α - j, including the endpoint j = 1. -/
noncomputable section
namespace Unified.Local18

def stepTime (n : ℕ) := ((2:ℝ)⁻¹)^n
def stepRatio (d : ℝ) := (2:ℝ) ^ d⁻¹
def smallFee (d : ℝ) := (8 * stepRatio d)⁻¹
def barrierStart (d j C : ℝ) := (smallFee d ^ j / C) ^ d⁻¹
def barrier (d j C : ℝ) (n : ℕ) := barrierStart d j C * (stepRatio d)⁻¹ ^ n

theorem stepTime_pos (n : ℕ) : 0 < stepTime n := by unfold stepTime; positivity

theorem ratio_gt_one {d : ℝ} (hd : 0 < d) : 1 < stepRatio d :=
  Real.one_lt_rpow (by norm_num) (inv_pos.mpr hd)

theorem smallFee_pos (d : ℝ) : 0 < smallFee d := by unfold smallFee stepRatio; positivity

theorem barrier_pos {C : ℝ} (hc : 0 < C) (d j : ℝ) :
    0 < barrierStart d j C := by
  have := smallFee_pos d
  unfold barrierStart
  positivity

theorem contraction_rate (d : ℝ) : stepRatio d * (4 * smallFee d) < 1 := by
  have pq : 0 < stepRatio d := by unfold stepRatio; positivity
  unfold smallFee
  rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  linarith

theorem barrier_price {d C : ℝ} (hd : 0 < d) (hc : 0 < C) (j : ℝ) (n : ℕ) :
    C * barrier d j C n ^ d = smallFee d ^ j * stepTime n := by
  have pq := zero_lt_one.trans (ratio_gt_one hd)
  have pu := smallFee_pos d
  rw [barrier, Real.mul_rpow (barrier_pos hc d j).le (by positivity),
    ← Real.rpow_pow_comm (by positivity), Real.inv_rpow pq.le,
    show stepRatio d ^ d = 2 from Real.rpow_inv_rpow (by norm_num) hd.ne',
    barrierStart, Real.rpow_inv_rpow (by positivity) hd.ne', ← mul_assoc,
    mul_div_cancel₀ _ hc.ne']
  rfl

/-- The local near estimate is the j-th power of the integrated
Hölder bound. For j = 1 its last factor is 1 even at zero mass. -/
theorem from_near {d j C m x : ℝ} {n : ℕ} (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (hm : 0 ≤ m) (hx : 0 ≤ x)
    (near : x ^ j ≤ C * barrier d j C n ^ d * m * (stepTime n * m) ^ (j-1)) :
    x ≤ smallFee d * (stepTime n * m) := by
  have hu := smallFee_pos d
  have hr := stepTime_pos n
  have hi : 0 ≤ stepTime n * m := mul_nonneg hr.le hm
  apply (Real.rpow_le_rpow_iff hx (mul_nonneg hu.le hi) (zero_lt_one.trans_le hj)).mp
  refine near.trans_eq ?_
  rw [barrier_price hd hc, Real.mul_rpow hu.le hi, mul_assoc (smallFee d ^ j),
    mul_assoc (smallFee d ^ j)]
  congr 1
  have h := Real.rpow_add_of_nonneg hi (by norm_num : (0:ℝ) ≤ 1) (sub_nonneg.mpr hj)
  rw [Real.rpow_one, show 1+(j-1) = j by ring] at h
  exact h.symm

theorem from_averages {d j C m x y next : ℝ} {n : ℕ} (hd : 0 < d) (hj : 1 ≤ j)
    (hc : 0 < C) (hm : 0 ≤ m) (hx : 0 ≤ x)
    (near : x ^ j ≤ C * barrier d j C n ^ d * m * (stepTime n * m) ^ (j-1))
    (far : y ≤ smallFee d * (stepTime n * m))
    (average : (stepTime n / 2) * next ≤ x + y) :
    next ≤ 4 * smallFee d * m := by
  have a := from_near hd hj hc hm hx near
  apply (mul_le_mul_iff_right₀ (stepTime_pos n)).mp
  linarith only [a,far,average]

end Unified.Local18
