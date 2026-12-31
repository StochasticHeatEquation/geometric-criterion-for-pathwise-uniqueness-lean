import Unified.Local17.BoundedDrift

/-! At the fixed scale the main and both auxiliary powers share
one common price. The exceptional term costs a 26th power, leaving
one inverse power after absorbing the denominator of degree 12. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def rawWeight (u : ℝ) (m : ℕ) (ν : FM) := moment ν 128 ^ u / (1+moment ν 1)^m

theorem raw_restore {u : ℝ} (hu : 0 < u) (m : ℕ) :
    restoreZero 0 (weight Y Z u m) = rawWeight u m := by
  funext ν
  by_cases h : ν = 0
  · rw [h,restoreZero_zero,rawWeight,moment_zero,Real.zero_rpow hu.ne',zero_div]
  exact restoreZero_val _ ⟨ν,h⟩

theorem large_ratio {D x z w u i : ℝ} {m : ℕ} (hd : 4 ≤ D) (hx : 0 ≤ x)
    (hz : 1 ≤ z) (hw : 0 ≤ w) (hu : u ∈ Icc (1/8:ℝ) (3/8))
    (hm : m ∈ Icc 8 12) (e : (w ≤ D*z/2 ∧ i=1) ∨ (D*z/2 < w ∧ i=0)) :
    x^u * ((1+z)/(1+w))^m ≤
      (4/D)^8 * (1+x) + ((1+x) + (1+z)^26 * i)/(1+z) := by
  have dp : 0 < D := by linarith
  have zh : 1 ≤ 1+z := by linarith
  have zp : 0 < 1+z := by linarith
  have r : 0 ≤ (1+z)/(1+w) := by positivity
  have h : x^u ≤ (1+x)^(1/2:ℝ) :=
    (Real.rpow_le_rpow hx (le_add_of_nonneg_left zero_le_one)
      (by linarith [hu.1] : 0 ≤ u)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hx) (by linarith [hu.2]))
  rcases e with ⟨_,rfl⟩ | ⟨big,rfl⟩
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_one,le_div_iff₀ zp,mul_assoc]
    have v : ((1+z)/(1+w))^m * (1+z) ≤ (1+z)^13 := by
      rw [show 13 = 12+1 from rfl,pow_succ]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ r (div_le_self zp.le (le_add_of_nonneg_right hw)) m).trans
          (pow_le_pow_right₀ zh hm.2)) zp.le
    refine (mul_le_mul h v (by positivity) (by positivity)).trans ?_
    have sq : ((1+x)^(1/2:ℝ))^2 = 1+x := by
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+x)]
      norm_num
    rw [show (1+z)^26 = ((1+z)^13)^2 by ring]
    nlinarith [sq_nonneg ((1+x)^(1/2:ℝ) - (1+z)^13)]
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have r1 : (1+z)/(1+w) ≤ 4/D := by
      rw [div_le_div_iff₀ (by positivity) dp]
      nlinarith
    have r2 := (pow_le_pow_left₀ r r1 m).trans
      (pow_le_pow_of_le_one (by positivity : 0 ≤ 4/D) ((div_le_one dp).mpr hd) hm.1)
    rw [mul_comm (x^u)]
    exact mul_le_mul r2 (h.trans
      ((Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hx)
        (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))) (by positivity) (by positivity)

end Unified.Local17.Physical

#check Unified.Local17.Physical.rawWeight
#print axioms Unified.Local17.Physical.rawWeight
#check Unified.Local17.Physical.raw_restore
#print axioms Unified.Local17.Physical.raw_restore
#check Unified.Local17.Physical.large_ratio
#print axioms Unified.Local17.Physical.large_ratio
