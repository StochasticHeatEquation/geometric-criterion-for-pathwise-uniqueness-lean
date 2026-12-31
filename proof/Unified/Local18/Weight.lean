import Unified.Local18.Truncation

/-!
Three ranges for H ≤ C V. The constant is chosen before the initial
measure. CriticalGeometry.wide 128 is definitionally the RHS weight.
-/
noncomputable section
open MeasureTheory SheTheorem

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

def weight (μ : FM) : ℝ :=
  moment μ 128 ^ (1 / 4 : ℝ) * (1 + moment μ 1) ^ (-8 : ℝ)

theorem weight_eq (μ : FM) :
    weight μ = moment μ 128 ^ (1 / 4 : ℝ) / (1 + moment μ 1) ^ 8 := by
  rw [weight, Real.rpow_neg (by linarith [moment_nonneg μ 1] : 0 ≤ 1 + moment μ 1),
    Real.rpow_ofNat, ← div_eq_mul_inv]

theorem first_moment_le (μ : FM) {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 4) :
    moment μ t ≤ 12 * moment μ 128 :=
  (narrow_moment μ ht ht').trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr (by norm_num)) (moment_nonneg μ 128))

/-- The supremum form of the discarded cost in the candidate argument.
It is uniform in Y and Z, with no bound on the unweighted total mass. -/
theorem weighted_tail_sup {Z Y : ℝ} (hz : 0 < Z) (hy : 0 ≤ Y) (cap : Y ≤ (1 + Z) ^ 32) :
    Y * sSup ((fun y => heatKernel 4 y / heatKernel 128 y) ''
      {y : ℝ | radius Z < |y|}) ≤ 12 * Z ^ (-12 : ℝ) := by
  have s : sSup ((fun y => heatKernel 4 y / heatKernel 128 y) ''
      {y : ℝ | radius Z < |y|}) ≤ Real.sqrt 128 / (1 + Z) ^ 44 := by
    apply csSup_le
    · have h : radius Z < |radius Z + 1| :=
        (show radius Z < radius Z + 1 by linarith).trans_le (le_abs_self _)
      exact ⟨_, radius Z + 1, h, rfl⟩
    rintro _ ⟨y, h, rfl⟩
    exact outside_ratio hz.le h
  rw [Real.rpow_neg hz.le, Real.rpow_ofNat, ← div_eq_mul_inv]
  refine le_trans (b := 12 / (1 + Z) ^ 12) ?_ (div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (pow_le_pow_left₀ hz.le (by linarith) _))
  refine (mul_le_mul_of_nonneg_left s hy).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    show (44 : ℕ) = 32 + 12 by decide, pow_add, ← mul_assoc (12 : ℝ), mul_comm Y]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num))
    cap hy (by norm_num)) (by positivity)

theorem small_hit {H A : ℝ} {μ : FM} (ha : 0 ≤ A) (h1 : H ≤ 1)
    (hs : H ≤ A * moment μ 4) :
    H ≤ max 1 (12 * A) * moment μ 128 ^ (1 / 4 : ℝ) := by
  have hy := moment_nonneg μ 128
  rcases le_total (moment μ 128) 1 with h | h
  · have he : moment μ 128 ≤ moment μ 128 ^ (1 / 4 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hy h
        (by norm_num) (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    refine hs.trans ((mul_le_mul_of_nonneg_left
      (first_moment_le μ (t := 4) (by norm_num) le_rfl) ha).trans ?_)
    rw [← mul_assoc, mul_comm A]
    exact mul_le_mul (le_max_right _ _) he hy (le_trans zero_le_one (le_max_left _ _))
  exact h1.trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (Real.one_le_rpow h (by norm_num)))

theorem weight_large_wide (μ : FM) (hy : (1 + moment μ 1) ^ 32 ≤ moment μ 128) :
    1 ≤ weight μ := by
  have hz := moment_nonneg μ 1
  rw [weight_eq, le_div_iff₀ (by positivity), one_mul]
  have e := Real.rpow_le_rpow (by positivity) hy (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  rw [← Real.rpow_natCast_mul (by positivity), show ((32 : ℕ) : ℝ) * (1 / 4) = 8 by norm_num,
    Real.rpow_ofNat] at e
  exact e

/-- Constants in both estimates are independent of μ. The difficult
large-Z estimate is used only when Y ≤ (1+Z)^32. -/
theorem upper_of_ranges (H : FM → ℝ) {A B L : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : 24 ≤ L) (h1 : ∀ μ, H μ ≤ 1) (hs : ∀ μ, H μ ≤ A * moment μ 4)
    (ht : ∀ μ, L ≤ moment μ 1 → moment μ 128 ≤ (1 + moment μ 1) ^ 32 →
      H μ ≤ B / (1 + moment μ 1) ^ 10) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ, H μ ≤ C * weight μ := by
  let S := max 1 (12 * A)
  let C := max 1 (max (S * (1 + L) ^ 8) B)
  have c1 : 1 ≤ C := le_max_left _ _
  have pc := zero_le_one.trans c1
  refine ⟨C, pc, fun μ => ?_⟩
  have hz := moment_nonneg μ 1
  have hy := moment_nonneg μ 128
  have pq : 1 ≤ 1 + moment μ 1 := le_add_of_nonneg_right hz
  rcases le_total ((1 + moment μ 1) ^ 32) (moment μ 128) with huge | cap
  · exact (h1 μ).trans (one_le_mul_of_one_le_of_one_le c1 (weight_large_wide μ huge))
  rw [weight_eq, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  rcases le_total (moment μ 1) L with low | high
  · have hS : 0 ≤ S := le_trans zero_le_one (le_max_left _ _)
    have hq := pow_le_pow_left₀ (zero_le_one.trans pq)
      (show 1 + moment μ 1 ≤ 1 + L by linarith) 8
    have e : S * (1 + L) ^ 8 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    refine (mul_le_mul (small_hit ha (h1 μ) (hs μ)) hq (by positivity)
      (mul_nonneg hS (Real.rpow_nonneg hy _))).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right e (Real.rpow_nonneg hy _)
  have hy1 : 1 ≤ moment μ 128 := by
    linarith only [hl, high, first_moment_le μ (t := 1) le_rfl (by norm_num)]
  have hq := pow_le_pow_right₀ pq (show (8 : ℕ) ≤ 10 by decide)
  have h := (ht μ high cap).trans (div_le_div_of_nonneg_left hb (by positivity) hq)
  exact ((le_div_iff₀ (by positivity)).mp h).trans
    (((le_max_right _ _).trans (le_max_right _ _) : B ≤ C).trans
      (le_mul_of_one_le_right pc (Real.one_le_rpow hy1 (by norm_num))))

end Unified.Local18
