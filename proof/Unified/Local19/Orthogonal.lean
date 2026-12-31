import Unified.Local19.Nodes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Source: 25b7dffd, chebyshev-cardinal-row-proof.tex.
The finite cosine transform is proved at all positive orders.
No estimates on trigonometric values at rounded nodes are needed. -/

noncomputable section
open Finset Real

namespace Unified.Local19

variable {n : ℕ}

theorem cosine_sum_zero {m : ℕ} (hm : 0 < m) (hmn : m < 2 * n) :
    ∑ i : Fin n, cos ((m : ℝ) * angle n i) = 0 := by
  have hn : 0 < n := by omega
  let t : ℝ := m * π / (2 * n)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < π := by
    have hm' : (m : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hmn
    unfold t
    rw [div_lt_iff₀ (by positivity), mul_comm π]
    exact mul_lt_mul_of_pos_right hm' pi_pos
  let S : ℕ → ℝ := fun k => sin (k * t * 2)
  have hstep (i : ℕ) : 2 * sin t * cos (m * angle n i) = S (i + 1) - S i := by
    have ha : ((i + 1 : ℕ) : ℝ) * t * 2 = m * angle n i + t := by
      unfold angle t
      push_cast
      ring
    have hb : (i : ℝ) * t * 2 = m * angle n i - t := by unfold angle t; ring
    unfold S
    rw [ha, hb, sin_add, sin_sub]
    ring
  have hend : (n : ℝ) * t * 2 = m * π := by unfold t; field_simp
  apply mul_left_cancel₀ (show 2 * sin t ≠ 0 from
    mul_ne_zero two_ne_zero (sin_pos_of_pos_of_lt_pi ht ht').ne')
  rw [Fin.sum_univ_eq_sum_range (fun i => cos ((m : ℝ) * angle n i)), mul_sum, mul_zero]
  simp_rw [hstep]
  rw [sum_range_sub S]
  simp [S, hend, sin_nat_mul_pi]

def wave (i j : Fin n) : ℝ := cos ((j.val : ℝ) * angle n i)

def weight (j : Fin n) : ℝ := if j.val = 0 then 1 / (n : ℝ) else 2 / (n : ℝ)

private theorem wave_pair (j k : Fin n) (hkj : k.val ≤ j.val) :
    2 * (∑ i : Fin n, wave i j * wave i k) =
      (∑ i : Fin n, cos (((j.val + k.val : ℕ) : ℝ) * angle n i)) +
      (∑ i : Fin n, cos (((j.val - k.val : ℕ) : ℝ) * angle n i)) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_add, Nat.cast_sub hkj, add_mul, sub_mul, cos_add, cos_sub]
  unfold wave
  ring

private theorem wave_off_diag_lt (j k : Fin n) (hkj : k < j) :
    (∑ i : Fin n, wave i j * wave i k) = 0 := by
  have he := wave_pair j k (Fin.le_def.mp hkj.le)
  have hlt := Fin.lt_def.mp hkj
  rw [cosine_sum_zero (m := j.val + k.val) (by omega) (by omega),
    cosine_sum_zero (m := j.val - k.val) (by omega) (by omega)] at he
  linarith

theorem wave_off_diag (j k : Fin n) (hjk : j ≠ k) :
    (∑ i : Fin n, wave i j * wave i k) = 0 := by
  rcases lt_or_gt_of_ne hjk with h | h
  · simp_rw [mul_comm (wave _ j)]
    exact wave_off_diag_lt k j h
  exact wave_off_diag_lt j k h

theorem wave_diag (j : Fin n) :
    (∑ i : Fin n, wave i j * wave i j) = if j.val = 0 then (n : ℝ) else n / 2 := by
  by_cases hj : j.val = 0
  · simp [wave, hj]
  have he := wave_pair j j le_rfl
  rw [cosine_sum_zero (m := j.val + j.val) (by omega) (by omega), Nat.sub_self] at he
  simp at he
  rw [ite_eq_right hj]
  linarith

theorem wave_inverse_left (j k : Fin n) :
    (∑ i : Fin n, (weight j * wave i j) * wave i k) = if j = k then 1 else 0 := by
  simp_rw [mul_assoc, ← mul_sum]
  by_cases hjk : j = k
  · subst k
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
    rw [wave_diag, ite_eq_left rfl, weight]
    split <;> field_simp
  rw [wave_off_diag j k hjk, mul_zero, ite_eq_right hjk]

/-- A left inverse of the square cosine matrix is also a right inverse. -/
theorem wave_inverse_right (i k : Fin n) :
    (∑ j : Fin n, wave i j * (weight j * wave k j)) = if i = k then 1 else 0 := by
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c => wave r c
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c => weight r * wave c r
  have hvw : V * W = 1 := by
    ext j r
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact wave_inverse_left j r
  have hwv : W * V = 1 := mul_eq_one_comm.mp hvw
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i k) hwv
  simpa only [Matrix.mul_apply, Matrix.one_apply, W, V, Matrix.of_apply] using h

end Unified.Local19
