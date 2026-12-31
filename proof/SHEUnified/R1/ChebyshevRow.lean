import Mathlib.Algebra.BigOperators.Field
import Unified.Local19.Cardinal

/- Identify the Euclidean norm of interpolation on the full zero set.
   The maximizing data are the normalized cardinal row itself. -/
noncomputable section
open Polynomial Finset Real
namespace SHEUnified.R1
open Unified.Local19

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def chebZero (n : ℕ) (i : Fin n) := cos (angle n i)

private theorem neg_zero_node {n : ℕ} (i : Fin n) :
    -chebZero n i = node (-1) 1 n i := by
  unfold chebZero node
  ring

private theorem zeros_inj (n : ℕ) : Function.Injective (chebZero n) := by
  intro i j h
  apply (node_strictMono (show (-1:ℝ) < 1 by norm_num) n).injective
  rw [← neg_zero_node, ← neg_zero_node, h]

theorem chebyshev_zero_set {n : ℕ} (hn : 0 < n) :
    univ.image (chebZero n) = (firstKind n).roots.toFinset ∧
    (firstKind n).roots.toFinset.card = n := by
  have hd := (firstKind_degree_lc n).1
  have hne : firstKind n ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hd]; exact hn)
  have hc : (univ.image (chebZero n)).card = n := by
    rw [card_image_of_injective _ (zeros_inj n), card_univ, Fintype.card_fin]
  have he : univ.image (chebZero n) = (firstKind n).roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hne]
      change (firstKind n).eval (chebZero n i) = 0
      have h := nodal_node (show (-1:ℝ) < 1 by norm_num) i
      rw [nodal, eval_mul, eval_C, eval_comp, coordinate_node (by norm_num : (-1:ℝ) < 1)] at h
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num)))
    · rw [hc]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd.le)
  exact ⟨he, he ▸ hc⟩

def atChebZeros {n : ℕ} (y : Fin n → ℝ) :=
  (interpolant (-1) 1 y).comp (-X)

/-- Interpolation in the standard variable, reversing the coordinate
    convention used for increasing nodes on physical panels. -/
theorem chebyshev_interpolation {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    (atChebZeros y).natDegree < n ∧
    (∀ i, (atChebZeros y).eval (chebZero n i) = y i) ∧
    (∀ P : ℝ[X], P.natDegree < n → (∀ i, P.eval (chebZero n i) = y i) →
      P = atChebZeros y) ∧
    ∀ u, (atChebZeros y).eval u = ∑ i, row u i * y i := by
  have hl : (-1:ℝ) < 1 := by norm_num
  have hd : (atChebZeros y).natDegree < n := by
    rw [atChebZeros, natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    exact interpolant_degree hl hn y
  have he (i) : (atChebZeros y).eval (chebZero n i) = y i := by
    rw [atChebZeros, eval_comp, eval_neg, eval_X, neg_zero_node, interpolant_node hl]
  refine ⟨hd, he, ?_, ?_⟩
  · intro P hp h
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (zeros_inj n)
    · exact fun i => (h i).trans (he i).symm
    rw [Fintype.card_fin]
    exact max_lt hp hd
  · intro u
    rw [atChebZeros, eval_comp, eval_neg, eval_X, interpolant_eval]
    have hh : (coordinate (-1) 1).eval (-u) = u := by
      simp only [coordinate, eval_add, eval_mul, eval_X, eval_C]
      ring
    rw [hh]

/-- The squared norm is expressed as the greatest squared evaluation
    on the Euclidean unit ball of the data. -/
theorem chebyshev_cardinal_norm {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu : u ∈ Set.Icc (-1) 1) :
    IsGreatest {z : ℝ | ∃ y : Fin n → ℝ, (∑ i, y i ^ 2) ≤ 1 ∧
      (atChebZeros y).eval u ^ 2 = z}
      ((1 + 2 * ∑ j ∈ univ.erase (⟨0, hn⟩ : Fin n), (firstKind j.val).eval u ^ 2) / n) ∧
    (1 + 2 * ∑ j ∈ univ.erase (⟨0, hn⟩ : Fin n), (firstKind j.val).eval u ^ 2) / n ≤
      (2*(n:ℝ)-1)/n := by
  rw [← cardinal_identity hn u]
  refine ⟨?_, cardinal_bound hn hu⟩
  let B := ∑ i : Fin n, row u i ^ 2
  have hB : 0 < B := by
    unfold B
    rw [cardinal_identity hn]
    have hsum : 0 ≤ ∑ j ∈ univ.erase (⟨0, hn⟩ : Fin n), (firstKind j.val).eval u ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hs : (√B)^2 = B := Real.sq_sqrt hB.le
  constructor
  · let y : Fin n → ℝ := fun i => row u i / √B
    refine ⟨y, ?_, ?_⟩
    · apply le_of_eq
      unfold y
      simp_rw [div_pow, hs]
      rw [← Finset.sum_div]
      exact div_self hB.ne'
    · rw [(chebyshev_interpolation hn y).2.2.2]
      unfold y
      simp_rw [← mul_div_assoc, ← sq]
      rw [← Finset.sum_div, div_pow, hs]
      change B^2 / B = B
      field_simp
  · rintro z ⟨y, hy, rfl⟩
    rw [(chebyshev_interpolation hn y).2.2.2]
    exact (sum_mul_sq_le_sq_mul_sq univ (row u) y).trans
      (mul_le_of_le_one_right hB.le hy)

end SHEUnified.R1
end
