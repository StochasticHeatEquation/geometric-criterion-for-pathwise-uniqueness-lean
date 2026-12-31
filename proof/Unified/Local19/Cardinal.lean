import Unified.Local19.Orthogonal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-! Source: 25b7dffd, chebyshev-cardinal-row.tex and cert-chebyshev.tex.
Build the actual data-to-polynomial operator and bound its value on the
entire closed interval. The zero frequency is counted only once. -/

noncomputable section
open Finset Real Polynomial
open Set (Icc)

namespace Unified.Local19

variable {n : ℕ} {l h x u B : ℝ}

/-- Row in the standard coordinate u. -/
def row (u : ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, (firstKind j.val).eval u * (weight j * wave i j)

theorem row_node (i k : Fin n) :
    row (cos (angle n i)) k = if i = k then 1 else 0 := by
  unfold row
  simp_rw [firstKind_cos]
  exact wave_inverse_right i k

theorem row_wave (u : ℝ) (k : Fin n) :
    (∑ i : Fin n, row u i * wave i k) = (firstKind k.val).eval u := by
  unfold row
  simp_rw [sum_mul]
  rw [sum_comm]
  have hterm (j : Fin n) :
      (∑ i : Fin n, (firstKind j.val).eval u * (weight j * wave i j) * wave i k) =
      (firstKind j.val).eval u * (if j = k then 1 else 0) := by
    rw [← wave_inverse_left j k, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp_rw [hterm]
  simp

theorem row_square_sum (n : ℕ) (u : ℝ) :
    (∑ i : Fin n, row u i ^ 2) =
    ∑ j : Fin n, weight j * (firstKind j.val).eval u ^ 2 := by
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (firstKind j.val).eval u * weight j * (row u i * wave i j) := by
      apply sum_congr rfl
      intro i _
      rw [sq]
      conv_lhs => rhs; unfold row
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← mul_sum, row_wave]
      ring

/-- The erased index is j = 0. This includes the empty sum for n = 1. -/
theorem cardinal_identity (hn : 0 < n) (u : ℝ) :
    (∑ i : Fin n, row u i ^ 2) =
    (1 + 2 * ∑ j ∈ univ.erase (⟨0, hn⟩ : Fin n), (firstKind j.val).eval u ^ 2) / n := by
  let z : Fin n := ⟨0, hn⟩
  rw [row_square_sum, ← add_sum_erase _ _ (mem_univ z)]
  have hz : weight z * (firstKind z.val).eval u ^ 2 = 1 / n := by simp [z, weight, firstKind]
  have hs : (∑ j ∈ univ.erase z, weight j * (firstKind j.val).eval u ^ 2) =
      2 / (n : ℝ) * ∑ j ∈ univ.erase z, (firstKind j.val).eval u ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj0 : j.val ≠ 0 := fun e => (mem_erase.mp hj).1 (Fin.ext e)
    rw [weight, ite_eq_right hj0]
  rw [hz, hs]
  dsimp only [z]
  ring

theorem cardinal_bound (hn : 0 < n) (hu : u ∈ Set.Icc (-1) 1) :
    (∑ i : Fin n, row u i ^ 2) ≤ (2 * (n : ℝ) - 1) / n := by
  let z : Fin n := ⟨0, hn⟩
  have hs : (∑ j ∈ univ.erase z, (firstKind j.val).eval u ^ 2) ≤ (n : ℝ) - 1 := by
    calc
      _ ≤ ∑ _j ∈ univ.erase z, (1 : ℝ) := by
        apply sum_le_sum
        intro j _
        have hsq := sq_le_sq.mpr (show |(firstKind j.val).eval u| ≤ |(1 : ℝ)| by
          rw [abs_one]; exact firstKind_bound _ hu)
        simpa using hsq
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ z),
          card_univ, Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
  rw [cardinal_identity hn]
  apply div_le_div_of_nonneg_right _ (by positivity)
  dsimp only [z] at hs
  linarith

/-- Concrete polynomial for supplied data in the original increasing order. -/
def interpolant (l h : ℝ) (y : Fin n → ℝ) : ℝ[X] :=
  ∑ i : Fin n, C (y i) * ∑ j : Fin n, C (weight j * wave i j) *
    (firstKind j.val).comp (coordinate l h)

theorem interpolant_degree (hl : l < h) (hn : 0 < n) (y : Fin n → ℝ) :
    (interpolant l h y).natDegree < n := by
  suffices (interpolant l h y).natDegree ≤ n - 1 by omega
  unfold interpolant
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp, (firstKind_degree_lc j.val).1, (coordinate_degree_lc hl).1]
  omega

theorem interpolant_eval (l h x : ℝ) (y : Fin n → ℝ) :
    (interpolant l h y).eval x = ∑ i, row ((coordinate l h).eval x) i * y i := by
  rw [interpolant, eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_finsetSum, mul_comm (y i), row]
  congr 1
  exact sum_congr rfl fun j _ => by rw [eval_mul, eval_C, eval_comp, mul_comm]

theorem interpolant_node (hl : l < h) (y : Fin n → ℝ) (i : Fin n) :
    (interpolant l h y).eval (node l h n i) = y i := by
  rw [interpolant_eval, coordinate_node hl]
  simp [row_node]

theorem interpolant_unique (hl : l < h) (hn : 0 < n) (y : Fin n → ℝ)
    {P : ℝ[X]} (hdeg : P.natDegree < n) (hp : ∀ i, P.eval (node l h n i) = y i) :
    P = interpolant l h y := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (node_strictMono hl n).injective
  · exact fun i => (hp i).trans (interpolant_node hl y i).symm
  rw [Fintype.card_fin]
  exact max_lt hdeg (interpolant_degree hl hn y)

/-- The bound is on arbitrary nodal data, so it also propagates table errors. -/
theorem cert_chebyshev_norm (hl : l < h) (hn : 0 < n) (hB : 0 ≤ B)
    (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ B) (hx : x ∈ Set.Icc l h) :
    |(interpolant l h y).eval x| ≤ √(2 * (n : ℝ) - 1) * B := by
  let u := (coordinate l h).eval x
  have hr := cardinal_bound hn (coordinate_mem hl hx)
  have hy' : (∑ i : Fin n, y i ^ 2) ≤ n * B ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin n, B ^ 2 := sum_le_sum fun i _ => sq_le_sq.mpr
        (by rw [abs_of_nonneg hB]; exact hy i)
      _ = _ := by simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
  rw [interpolant_eval]
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (∑ i : Fin n, row u i ^ 2) * ∑ i : Fin n, y i ^ 2 :=
      sum_mul_sq_le_sq_mul_sq univ (row u) y
    _ ≤ ((2 * (n : ℝ) - 1) / n) * (n * B ^ 2) :=
      mul_le_mul hr hy' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow, Real.sq_sqrt h2]; field_simp

end Unified.Local19
