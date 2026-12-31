import Family
open Unified.Local19 Finset
noncomputable section
namespace CertStream
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
theorem mass_bound (j : ℕ) (hj : j < 15) {x β : ℝ}
    (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval) :
    ∑ i, |wa j x β i| ≤ 7 := by
  let f := fun i : ℕ => if i < 9 then (if 0 ≤ weight j x β i then (1:ℝ) else -1) else 0
  have h (i : ℕ) (_ : i < 17) : |f i-0| ≤ noise 1 i := by
    unfold f noise
    split_ifs <;> norm_num
  have h1 : x ∈ Set.Icc (1/3:ℝ) (1633/4000) := hx
  have h2 : β ∈ Set.Icc (0:ℝ) (1/2) := hb
  have e : |CertRows.coeff (fun _ _ _ => f) j 0 x β -
      CertRows.coeff (fun _ _ _ _ => 0) j 0 x β| ≤ CertRows.err (noise 1) j :=
    CertRows.panel_variation h1.1 h1.2 h2.1 h2.2 h j hj
  rw [decompose _ _ hj,decompose _ _ hj] at e
  have ha (i : Fin 9) : wa j x β i*f i = |wa j x β i| := by
    simp only [f,ite_eq_left i.isLt,wa]
    split
    · next h => rw [mul_one,abs_of_nonneg h]
    · next h => rw [mul_neg_one,abs_of_neg (lt_of_not_ge h)]
  have hd (i : Fin 8) : f (9+i.val) = 0 := by simp [f]
  simp only [ha,hd,mul_zero,sum_const_zero,add_zero,sub_zero] at e
  exact (le_abs_self _).trans (e.trans ((charge zero_le_one j hj).trans (by norm_num)))
#print axioms mass_bound
end CertStream
