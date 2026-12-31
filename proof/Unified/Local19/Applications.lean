import Unified.Local19.Certificate

/-! Direct row form of cert-chebyshev and its 32-node use in
25b7dffd, cert-quadrature-proof.tex. The latter interpolates the shifted
basis factor alone. No analytic assumption on the kernel at s = 0. -/

noncomputable section
open Finset Real

namespace Unified.Local19

/-- The ℓ¹ norm of each evaluation row. In particular it controls a
perturbation of either sign independently at every node. -/
theorem row_l1 (p : Panel) {x : ℝ} (hx : x ∈ p.interval) :
    (∑ i : Fin p.n, |row ((coordinate p.lo p.hi).eval x) i|) ≤ p.factor := by
  let u := (coordinate p.lo p.hi).eval x
  let y : Fin p.n → ℝ := fun i => if 0 ≤ row u i then 1 else -1
  have hy (i : Fin p.n) : |y i| ≤ 1 := by unfold y; split <;> simp
  have hsign (i : Fin p.n) : row u i * y i = |row u i| := by
    unfold y
    split
    next h => rw [abs_of_nonneg h, mul_one]
    next h => rw [abs_of_neg (lt_of_not_ge h), mul_neg_one]
  have h := p.fit_bound (by norm_num : (0 : ℝ) ≤ 1) y hy hx
  rw [p.fit_sum, mul_one] at h
  change |∑ i : Fin p.n, row u i * y i| ≤ p.factor at h
  simp_rw [hsign] at h
  exact (le_abs_self _).trans h

/-- The interpolation rule at the 32 specified nodes on [0,1]. -/
def shiftedPanel : Panel := ⟨0, 1, 32, by norm_num, by decide⟩

theorem shifted_error {G : ℝ → ℝ}
    (hG : DiscBound shiftedPanel.interval G 1.65 (4 * 10 ^ 8))
    {s : ℝ} (hs : s ∈ shiftedPanel.interval) :
    |G s - shiftedPanel.apply G s| ≤ 8 * 10 ^ 8 * (5 / 33) ^ 32 := by
  refine (shiftedPanel.fit_error (by norm_num) (by norm_num) hG hs).trans_eq ?_
  change 2 * (4 * 10 ^ 8) * (((1 : ℝ) - 0) / (4 * 1.65)) ^ 32 = _
  rw [show ((1 : ℝ) - 0) / (4 * 1.65) = 5 / 33 by norm_num]
  ring

/-- w already includes the kernel value. This is the extra error on
the quadrature nodes in [0,1], before adding tails and Gauss errors. -/
theorem shifted_weighted_error {G : ℝ → ℝ}
    (hG : DiscBound shiftedPanel.interval G 1.65 (4 * 10 ^ 8))
    {ι : Type} (S : Finset ι) (s w : ι → ℝ)
    (hs : ∀ i ∈ S, s i ∈ shiftedPanel.interval) (hw : ∑ i ∈ S, |w i| ≤ 6) :
    |(∑ i ∈ S, w i * G (s i)) - ∑ i ∈ S, w i * shiftedPanel.apply G (s i)| ≤
      48 * 10 ^ 8 * (5 / 33) ^ 32 := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, |w i * G (s i) - w i * shiftedPanel.apply G (s i)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, |w i| * (8 * 10 ^ 8 * (5 / 33) ^ 32) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (shifted_error hG (hs i hi)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right hw (by positivity :
        0 ≤ (8 : ℝ) * 10 ^ 8 * (5 / 33) ^ 32)).trans_eq (by ring)

end Unified.Local19
