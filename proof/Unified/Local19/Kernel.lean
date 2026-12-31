import Unified.Local19.StripBounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Real kernel of cert-data and the first 1710 rows of cert-tests (25b7dffd).
The exponent is allowed to have either sign on the full rectangle. -/

noncomputable section
open Real Finset

namespace Unified.Local19

def kernel0 (x β s : ℝ) : ℝ :=
  let d := (2 - β) * x
  exp ((d + β - 1) * log (1 - exp (s * (-1 / d)))) - 1

variable {x β a s : ℝ}

theorem kernel_cube (hx : x ∈ Set.Icc (1/3) (1633/4000)) (hβ : β ∈ Set.Icc 0 (1/2))
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : a ≤ s) : |kernel0 x β s| ^ 3 * a ≤ 2 := by
  let d := (2 - β) * x
  have hd : 0 < d := mul_pos (by linarith [hβ.2]) (by linarith [hx.1])
  have hd1 : d ≤ 1 := by
    unfold d
    nlinarith [hx.1, hx.2, hβ.1]
  have hq : -1 ≤ 3 * (d + β - 1) := by
    unfold d
    nlinarith [hx.1, hβ.1, hβ.2, mul_nonneg (sub_nonneg.mpr hx.1)
      (show 0 ≤ 2 - β by linarith [hβ.2])]
  have hsd : a ≤ s / d := (le_div_iff₀ hd).mpr (by nlinarith)
  let u := 1 - exp (-(s / d))
  have hu : 0 < u := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hu1 : u ≤ 1 := sub_le_self _ (exp_pos _).le
  have hlow : a ≤ 2 * u := by
    have he := one_div_le_one_div_of_le (by linarith : 0 < a + 1)
      (show a + 1 ≤ exp (s / d) by linarith [add_one_le_exp (s / d)])
    have h : 1 / (a + 1) ≤ 1 - a / 2 :=
      (div_le_iff₀ (by linarith : 0 < a + 1)).mpr (by nlinarith)
    unfold u
    rw [exp_neg, ← one_div]
    linarith
  let r := (d + β - 1) * log u
  have hr : exp r ^ 3 ≤ 1 / u := by
    rw [← exp_ofNat_mul, one_div, ← exp_log hu, ← exp_neg]
    rw [exp_le_exp]
    unfold r
    linarith [mul_le_mul_of_nonpos_right hq (log_nonpos hu.le hu1)]
  have heq : kernel0 x β s = exp r - 1 := by
    simp only [kernel0, r, u, d, show s * (-1 / ((2 - β) * x)) = -(s / ((2 - β) * x)) by
      ring]
  rw [heq]
  rcases le_total 1 (exp r) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ ≤ (1 / u) * a := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ zero_le_one) 3).trans hr) ha.le
      _ ≤ 2 := by rw [one_div, inv_mul_eq_div]; exact (div_le_iff₀ hu).mpr hlow
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ -(exp r - 1))
      (by linarith [exp_pos r] : -(exp r - 1) ≤ 1) 3
    nlinarith

/-- In the file order the first panel starts at 2⁻⁹⁰ and the last at 1/2. -/
def smallLeft (j : Fin 90) : ℝ := (1/2 : ℝ) ^ ((Fin.revPerm j).val + 1)

theorem smallLeft_bounds (j : Fin 90) : 0 < smallLeft j ∧ 2 * smallLeft j ≤ 1 := by
  unfold smallLeft
  rw [pow_succ]
  have h := pow_le_one₀ (n := (Fin.revPerm j).val)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  exact ⟨by positivity, by linarith⟩

theorem kernel_piece (hx : x ∈ Set.Icc (1/3) (1633/4000)) (hβ : β ∈ Set.Icc 0 (1/2))
    (j : Fin 90) (hs : smallLeft j ≤ s) :
    |kernel0 x β s| * smallLeft j ≤ 2 * (2/3 : ℝ) ^ (Fin.revPerm j).val := by
  obtain ⟨ha, ha1⟩ := smallLeft_bounds j
  have hc := kernel_cube hx hβ ha (by linarith) hs
  let k := (Fin.revPerm j).val
  have hsq : smallLeft j ^ 2 ≤ ((2/3 : ℝ) ^ k) ^ 3 := by
    unfold smallLeft
    rw [pow_succ (1/2 : ℝ) (Fin.revPerm j).val, mul_pow, pow_right_comm, pow_right_comm (2/3 : ℝ)]
    refine (mul_le_of_le_one_right (by positivity) (by norm_num)).trans ?_
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [mul_pow, mul_pow]
  calc
    _ = |kernel0 x β s| ^ 3 * smallLeft j * smallLeft j ^ 2 := by ring
    _ ≤ 2 * ((2/3 : ℝ) ^ k) ^ 3 := mul_le_mul hc hsq (sq_nonneg _) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 2 ^ 3) (by positivity)

end Unified.Local19
