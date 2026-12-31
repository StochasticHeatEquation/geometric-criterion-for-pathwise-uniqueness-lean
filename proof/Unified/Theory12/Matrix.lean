import Unified.Theory12.Exit
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed

/-! Identification with the finite killed semigroup, including the backward kernel. -/
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator
namespace Unified.Theory12

variable (D : Finset ℤ)

def jump : Matrix D D ℝ := Matrix.of fun i j =>
  ((if j.val = i.val + 1 then (1:ℝ) else 0) +
   (if j.val = i.val - 1 then (1:ℝ) else 0)) / 2

def zeroOutside (u : D → ℝ) (k : ℤ) := if h : k ∈ D then u ⟨k,h⟩ else 0

theorem pick (u : D → ℝ) (k : ℤ) :
    (∑ j : D, (if j.val = k then (1:ℝ) else 0) * u j) = zeroOutside D u k := by
  by_cases h : k ∈ D
  · let a : D := ⟨k,h⟩
    rw [Finset.sum_eq_single a]
    · simp [a, zeroOutside, h]
    · intro j _ hj
      rw [ite_eq_right (show j.val ≠ k from fun e => hj (Subtype.ext e)), zero_mul]
    · simp
  · have he (j : D) : j.val ≠ k := fun e => h (e ▸ j.property)
    simp [he, zeroOutside, h]

theorem jump_test (u : D → ℝ) (i : D) :
    (∑ j : D, jump D i j * u j) =
      (zeroOutside D u (i.val+1) + zeroOutside D u (i.val-1)) / 2 := by
  simp only [jump, Matrix.of_apply, div_mul_eq_mul_div, add_mul, ← Finset.sum_div,
    Finset.sum_add_distrib, pick]

def gen (l : ℝ) : Matrix D D ℝ := (l^2)⁻¹ • (jump D - 1)

theorem gen_test (l : ℝ) (u : D → ℝ) (i : D) :
    (gen D l *ᵥ u) i =
      (zeroOutside D u (i.val+1) + zeroOutside D u (i.val-1) - 2*u i) / (2*l^2) := by
  rw [gen, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, Matrix.mulVec, dotProduct, jump_test]
  ring

theorem jump_pow (n : ℕ) (i j : D) : (jump D ^ n) i j = walk (D : Set ℤ) n i j := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, walk, SetLike.mem_coe, i.property, ite_true]
    by_cases he : i = j
    · subst j; simp
    · simp [he, show j.val ≠ i.val from fun e => he (Subtype.ext e.symm)]
  | succ n ih =>
    have hz (k : ℤ) : zeroOutside D (fun m => (jump D ^ n) m j) k =
        walk (D : Set ℤ) n k j := by
      unfold zeroOutside
      split
      · exact ih _
      · next h => exact (walk_exterior _ _ _ _ (.inl h)).symm
    rw [pow_succ', Matrix.mul_apply, jump_test D (fun m => (jump D ^ n) m j), hz, hz,
      walk, step, ite_eq_left (show (i:ℤ) ∈ (D : Set ℤ) from i.property)]

theorem exp_entry (a : ℝ) (i j : D) :
    NormedSpace.exp (a • jump D) i j =
      ∑' n : ℕ, (a^n / n.factorial) * walk (D : Set ℤ) n i j := by
  have h := Matrix.hasSum_iff.mp
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (a • jump D)) i j
  refine h.tsum_eq.symm.trans ?_
  refine tsum_congr fun n => ?_
  simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, jump_pow]
  ring

theorem transition (l t : ℝ) (i j : D) :
    NormedSpace.exp (t • gen D l) i j = prob (D : Set ℤ) (t/l^2) i j := by
  let a := t/l^2
  have h : t • gen D l = (-a) • (1 : Matrix D D ℝ) + a • jump D := by
    rw [gen, smul_smul, smul_sub, neg_smul, add_comm, ← sub_eq_add_neg]
    rfl
  have he : NormedSpace.exp ((-a) • (1 : Matrix D D ℝ)) =
      Real.exp (-a) • (1 : Matrix D D ℝ) := by
    simpa only [Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one] using!
      (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix D D ℝ) (-a)).symm
  rw [h, Matrix.exp_add_of_commute _ _ (((Commute.one_left (jump D)).smul_left (-a)).smul_right a),
    he, Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul, exp_entry, ← tsum_mul_left]
  unfold prob
  refine tsum_congr fun n => ?_
  rw [clock, mul_assoc]

theorem gen_symm (l : ℝ) : (gen D l).IsSymm := by
  have h : (jump D).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, jump, Matrix.of_apply]
    split_ifs <;> first | norm_num1; done | omega
  unfold Matrix.IsSymm gen
  rw [Matrix.transpose_smul, Matrix.transpose_sub, h.eq, Matrix.transpose_one]

theorem prob_symm (a : ℝ) (i j : ℤ) :
    prob (D : Set ℤ) a i j = prob (D : Set ℤ) a j i := by
  by_cases hi : i ∈ D
  · by_cases hj : j ∈ D
    · have h : (a • gen D 1).IsSymm := by
        unfold Matrix.IsSymm
        rw [Matrix.transpose_smul, (gen_symm D 1).eq]
      have e := congrArg (fun M : Matrix D D ℝ => M ⟨j,hj⟩ ⟨i,hi⟩) h.exp.eq
      simpa only [Matrix.transpose_apply, transition, one_pow, div_one] using e
    · simp [prob, walk_exterior (D : Set ℤ) _ i j (.inr hj),
        walk_exterior (D : Set ℤ) _ j i (.inl hj)]
  · simp [prob, walk_exterior (D : Set ℤ) _ i j (.inl hi),
      walk_exterior (D : Set ℤ) _ j i (.inr hi)]

theorem backward (n : ℕ) (t x y : ℝ) :
    density (box n) n t x y = density (box n) n t y x := by
  let d := Finset.Ico (-((n:ℤ)^2)) ((n:ℤ)^2)
  have hd : (d : Set ℤ) = box n := by ext; simp [box, d]
  unfold density kernel
  rw [← hd, prob_symm d]

end Unified.Theory12
