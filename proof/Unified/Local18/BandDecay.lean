import Unified.Local18.Descent

/-!
Optimize the number of bands in CriticalGeometry.heatDescent (24c8b2aa).
The number may depend on the initial heat reading. The exponential
constants do not depend on the initial measure or on the pole.
-/
noncomputable section

namespace Unified.Local18

def bandRate (C : ℝ) : ℝ := Real.log 2 / (32 * (1 + C))

theorem bandRate_pos {C : ℝ} (hc : 0 ≤ C) : 0 < bandRate C :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem band_decay {p z C γ : ℝ} (hc : 0 ≤ C) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hz : 0 < z) (hp : p ≤ 1)
    (bands : ∀ n : ℕ, p ≤ (C * (1 + z ^ γ) / (z / (4 * ((n : ℝ) + 1)))) ^ n) :
    p ≤ 2 * Real.exp (-bandRate C * z ^ (1 - γ)) := by
  let v := z ^ (1 - γ) / (32 * (1 + C))
  let n := ⌊v⌋₊
  have hv : 0 ≤ v := by unfold v; positivity
  have ln : (n : ℝ) ≤ v := Nat.floor_le hv
  have un : v < (n : ℝ) + 1 := Nat.lt_floor_add_one v
  have b : p ≤ (1/2 : ℝ) ^ n := by
    by_cases hn : n = 0
    · simpa [hn] using hp
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have lo := (le_div_iff₀ (by positivity : 0 < 32 * (1+C))).mp ln
    have hw : 1 ≤ z ^ (1 - γ) := by nlinarith
    have hz' : 1 ≤ z := by
      by_contra! h
      exact (Real.rpow_lt_one hz.le h (sub_pos.mpr hg')).not_ge hw
    have hγ := Real.one_le_rpow hz' hg
    have he : z ^ (1 - γ) * z ^ γ = z := by
      rw [← Real.rpow_add hz, sub_add_cancel, Real.rpow_one]
    have h1 : C * 16 * ((n : ℝ) + 1) ≤ z ^ (1 - γ) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ z ^ γ by positivity)
    rw [he] at h2
    refine (bands n).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [div_le_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left (show 1 + z ^ γ ≤ 2 * z ^ γ by linarith)
      (show 0 ≤ C * ((n : ℝ) + 1) by positivity)
    linarith
  refine b.trans ?_
  have he : (1/2 : ℝ)^n = Real.exp (-(n : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num), one_div, inv_pow]
  rw [he, show 2 * Real.exp (-bandRate C * z ^ (1 - γ)) =
      Real.exp (Real.log 2 + -bandRate C * z ^ (1 - γ)) by
    rw [Real.exp_add, Real.exp_log (by norm_num)]]
  apply Real.exp_le_exp.mpr
  have e : -bandRate C * z ^ (1 - γ) = -(v * Real.log 2) := by
    unfold bandRate v
    ring
  rw [e]
  linarith [mul_lt_mul_of_pos_right un (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

end Unified.Local18
