import Unified.Local19.ParameterGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A majorant for cert-kernel-proof, 25b7dffd. With u=exp(-s/1.4)
and a=1-u, the bound a^(-0.9)-1 is at most u a^(-0.9).
The latter has an elementary primitive. -/

noncomputable section
open Real

namespace Unified.Local19

theorem exp_sub_majorant (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ exp ‖z‖ - 1 := by
  rw [Complex.exp_eq_exp_ℂ, Real.exp_eq_exp_ℝ]
  have hc := (NormedSpace.expSeries_div_hasSum_exp z).sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))
  have hr := (NormedSpace.expSeries_div_hasSum_exp ‖z‖).sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  refine hc.norm_le_of_bounded hr fun n => ?_
  by_cases hn : n = 0
  · subst n; simp
  · simp [hn, norm_pow]

theorem log_sub_majorant {u : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hr : r < 1) :
    ‖Complex.log (1-u)‖ ≤ -log (1-r) := by
  have hr0 := (norm_nonneg _).trans hu
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := r) (by rwa [abs_of_nonneg hr0])
  rw [← norm_neg]
  refine (Complex.hasSum_taylorSeries_neg_log' (hu.trans_lt hr)).norm_le_of_bounded h
    (fun n => ?_)
  rw [norm_div, norm_pow, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
    simpa using Complex.norm_natCast (n+1)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity)

def decayBound (s : ℝ) := exp (-s / 1.4)
def paramBound (s : ℝ) := decayBound s * (1 - decayBound s) ^ (-0.9 : ℝ)

theorem decayBound_lt {s : ℝ} (hs : 0 < s) : decayBound s < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hs) (by norm_num))

theorem paramBound_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ paramBound s :=
  mul_nonneg (exp_pos _).le (rpow_nonneg (sub_pos.mpr (decayBound_lt hs)).le _)

theorem complex_majorant {u t : ℂ} {s : ℝ} (hs : 0 < s)
    (ht : ‖t‖ ≤ 0.9) (hu : ‖u‖ ≤ decayBound s) :
    ‖Complex.exp (t * Complex.log (1-u)) - 1‖ ≤ paramBound s := by
  let a := 1 - decayBound s
  have ha : 0 < a := sub_pos.mpr (decayBound_lt hs)
  have ha1 : a ≤ 1 := sub_le_self _ (exp_pos _).le
  have hlog := log_sub_majorant hu (decayBound_lt hs)
  refine (exp_sub_majorant _).trans ?_
  rw [norm_mul]
  calc
    _ ≤ exp (0.9 * (-log a)) - 1 := by
      have hl : ‖t‖ * ‖Complex.log (1-u)‖ ≤ 0.9 * (-log a) :=
        mul_le_mul ht hlog (norm_nonneg _) (by norm_num)
      linarith [exp_le_exp.mpr hl]
    _ = a ^ (-0.9 : ℝ) - 1 := by
      rw [Real.rpow_def_of_pos ha, show 0.9 * (-log a) = log a * (-0.9) by ring]
    _ ≤ (1-a) * a ^ (-0.9 : ℝ) := by
      have hp : a * a ^ (-0.9 : ℝ) ≤ 1 := by
        have he := Real.rpow_add ha 1 (-0.9)
        rw [Real.rpow_one] at he
        rw [← he]
        exact Real.rpow_le_one ha.le ha1 (by norm_num)
      nlinarith
    _ = paramBound s := by simp [paramBound, a]

end Unified.Local19
