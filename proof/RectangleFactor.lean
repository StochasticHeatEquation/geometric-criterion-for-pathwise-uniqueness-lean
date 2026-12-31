import RectangleSum
open Real Finset
open scoped NNReal
noncomputable section
namespace RectangleScreen
variable {ι : Type*}

theorem exponents {β r : ℝ} (hr : 0 < r) (hr' : r < 1) (hb : 0 < β)
    (h : β < 3-2*r) : ∃ p q : ℝ, 0 ≤ p ∧ p < 1 ∧ 0 ≤ q ∧ q+r < 1 ∧ β = p+2*q := by
  obtain ⟨p,hp,hp'⟩ := exists_between (show max 0 (β-2*(1-r)) < min 1 β from
    max_lt (lt_min zero_lt_one hb) (lt_min (by linarith) (by linarith)))
  simp only [max_lt_iff,lt_min_iff] at hp hp'
  exact ⟨p,(β-p)/2,hp.1.le,hp'.1,by linarith,by linarith,by ring⟩

theorem factor {h p q r : ℝ} (hh : 0 < h) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r)
    {i j : ℕ} {d v : ℝ} (hi : ((i:ℝ)+1)*(h/2) ≤ d^2)
    (hj : ((j:ℝ)+1)*√h ≤ d) (hv : ((i:ℝ)+1)*(h/2) ≤ v) :
    d^(-(p+2*q)) * (h^((3:ℝ)/2) * v^(-r)) ≤ 2 * term (h/2) (q+r) i * term (√h) p j := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hj
  have hs : h^((3:ℝ)/2) = h * √h := by
    rw [Real.sqrt_eq_rpow,show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add hh, Real.rpow_one]
  have ht : d^(-(p+2*q)) = d^(-p) * (d^2)^(-q) := by
    rw [show -(p+2*q) = -p + 2*(-q) by ring,Real.rpow_add hd,Real.rpow_mul hd.le,Real.rpow_two]
  have a := Real.rpow_le_rpow_of_nonpos (by positivity) hi (neg_nonpos.mpr hq)
  have b := Real.rpow_le_rpow_of_nonpos (by positivity) hj (neg_nonpos.mpr hp)
  have c := Real.rpow_le_rpow_of_nonpos (by positivity) hv (neg_nonpos.mpr hr.le)
  rw [ht,hs]
  refine (mul_le_mul (mul_le_mul b a (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ h * √h)) (by
      have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
      positivity) (by positivity)).trans_eq ?_
  unfold term
  rw [neg_add,Real.rpow_add (by positivity : 0 < ((i:ℝ)+1)*(h/2))]
  ring

#print axioms factor
end RectangleScreen
