import Unified.Local18.Descent
import Unified.Local18.BandLimit

/-! Convert the positive-pole band bound to uniform inverse polynomial
probability for a fixed cap, with all constants outside the choice of state.
The normalization height is d^(-k)m, d in [400,401]. -/
open Filter Set MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18

theorem scaled_cap_probability_bound {α γ k C H : ℝ}
    (ha : 1 < α) (hg : γ < 1) (hk : 0 ≤ k) (hc : 0 ≤ C) (hH : 0 ≤ H) :
    ∃ A : ℝ, 0 < A ∧ ∀ m d p : ℝ, 0 ≤ m → d ∈ Icc (400:ℝ) 401 →
      p ≤ 1 →
      (2*H < m → p ≤ 2 * Real.exp (-bandRate C * (d^(-k) * m)^(1-γ))) →
      p ≤ A * (1+m)^(-10*α) := by
  let q := 10*α
  let a := bandRate C * ((401:ℝ)^(-k))^(1-γ)
  have qa : 0 < q := by unfold q; positivity
  have pa : 0 < a := by unfold a; exact mul_pos (bandRate_pos hc) (by positivity)
  obtain ⟨L,hL⟩ := exp_power_cut pa (sub_pos.mpr hg) q
  let M := max 1 (max L (2*H+1))
  let A := (1+M)^q + 2*2^q
  have hM : 1 ≤ M := le_max_left _ _
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  intro m d p hm hd hp hdes
  have md : 0 < d := by linarith [hd.1]
  have pm : 0 < 1+m := by linarith
  have he : (1+m)^(-10*α) = ((1+m)^q)⁻¹ := by
    rw [show -10*α = -q by unfold q; ring, Real.rpow_neg pm.le]
  rw [he, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos pm _)]
  by_cases h : m ≤ M
  · have z := Real.rpow_le_rpow pm.le (show 1+m ≤ 1+M by linarith) qa.le
    exact (mul_le_of_le_one_left (Real.rpow_nonneg pm.le _) hp).trans
      (z.trans (le_add_of_nonneg_right (by positivity)))
  · have hMm : M < m := lt_of_not_ge h
    have pm' : 0 < m := by linarith
    have lM : L ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have HM : 2*H+1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hd' : (401:ℝ)^(-k) ≤ d^(-k) :=
      Real.rpow_le_rpow_of_nonpos md hd.2 (neg_nonpos.mpr hk)
    have z := Real.rpow_le_rpow (by positivity : 0 ≤ (401:ℝ)^(-k)*m)
      (mul_le_mul_of_nonneg_right hd' hm) (sub_nonneg.mpr hg.le)
    rw [Real.mul_rpow (by positivity : 0 ≤ (401:ℝ)^(-k)) hm] at z
    have ez : Real.exp (-bandRate C * (d^(-k)*m)^(1-γ)) ≤
        Real.exp (-a * m^(1-γ)) := by
      apply Real.exp_le_exp.mpr
      unfold a
      nlinarith only [mul_le_mul_of_nonneg_left z (bandRate_pos hc).le]
    have eb := (hdes (by linarith)).trans (mul_le_mul_of_nonneg_left ez (by norm_num))
    have pw : (1+m)^q ≤ 2^q*m^q := by
      rw [← Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hm]
      exact Real.rpow_le_rpow pm.le (by linarith) qa.le
    have hv := hL m (lM.trans hMm.le) pm'
    have v := mul_le_mul eb pw (Real.rpow_nonneg pm.le _) (by positivity)
    calc
      p * (1+m)^q ≤ (2*Real.exp (-a*m^(1-γ)))*(2^q*m^q) := v
      _ = (2*2^q)*(m^q*Real.exp (-a*m^(1-γ))) := by ring
      _ ≤ 2*2^q := mul_le_of_le_one_right (by positivity) hv
      _ ≤ A := le_add_of_nonneg_left (by positivity)

end Unified.Local18
#print axioms Unified.Local18.scaled_cap_probability_bound
