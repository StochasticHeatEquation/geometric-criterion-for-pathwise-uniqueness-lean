import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Source: 25b7dffd, cert-data.tex and cert-chebyshev-proof.tex.
The data use increasing nodes. Thus our affine coordinate runs from
+1 to -1, and the leading coefficient correction is signed. -/

noncomputable section
open Polynomial Real
open Set (Icc)

namespace Unified.Local19

def angle (n j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * π / (2 * n)

def node (l h : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  l + (h - l) * (1 - cos (angle n j)) / 2

variable {l h x : ℝ} {n : ℕ}

theorem angle_mem (j : Fin n) : angle n j ∈ Icc 0 π := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hj : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
  unfold angle
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm π]
  exact mul_le_mul_of_nonneg_right (by linarith) pi_pos.le

theorem node_strictMono (hl : l < h) (n : ℕ) : StrictMono (node l h n) := by
  intro i j hij
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have ha : angle n i < angle n j := by
    unfold angle
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) pi_pos) (by positivity)
  have hc := strictAntiOn_cos (angle_mem i) (angle_mem j) ha
  unfold node
  exact add_lt_add_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hc 1) (sub_pos.mpr hl)) (by norm_num)) _

theorem node_mem (hl : l < h) (j : Fin n) : node l h n j ∈ Icc l h := by
  have hc := cos_mem_Icc (angle n j)
  have hm := mul_le_mul_of_nonneg_left (show 1 - cos (angle n j) ≤ 2 by linarith [hc.1])
    (sub_nonneg.mpr hl.le)
  have hp := mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hc.2)
  unfold node
  constructor <;> linarith

/-- Polynomial in the standard coordinate, T₀ = 1, T₁ = X. -/
def firstKind : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C 2 * X * firstKind (n + 1) - firstKind n

theorem firstKind_cos (θ : ℝ) (n : ℕ) : (firstKind n).eval (cos θ) = cos (n * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [firstKind]
  | one => simp [firstKind]
  | more n h0 h1 =>
    rw [firstKind, eval_sub, eval_mul, eval_mul, eval_C, eval_X, h1, h0]
    push_cast
    have e₀ : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
    have e₂ : ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ := by ring
    rw [e₀, e₂, cos_sub, cos_add]
    ring

theorem firstKind_bound (n : ℕ) (hx : x ∈ Icc (-1) 1) : |(firstKind n).eval x| ≤ 1 := by
  rw [← cos_arccos hx.1 hx.2, firstKind_cos]
  exact abs_cos_le_one _

theorem firstKind_degree_lc (n : ℕ) :
    (firstKind n).natDegree = n ∧ (firstKind n).leadingCoeff = 2 ^ (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [firstKind]
  | one => simp [firstKind]
  | more n h0 h1 =>
    have hne : firstKind (n + 1) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [h1.1]; omega)
    have hdeg : (C 2 * X * firstKind (n + 1)).natDegree = n + 2 := by
      rw [natDegree_mul (by simp) hne, natDegree_C_mul_X _ (by norm_num), h1.1]
      omega
    have hlt : (firstKind n).natDegree < (C 2 * X * firstKind (n + 1)).natDegree := by
      rw [hdeg, h0.1]
      omega
    rw [firstKind, natDegree_sub_eq_left_of_natDegree_lt hlt,
      leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), hdeg,
      leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, h1.2]
    simp [pow_succ']

def coordinate (l h : ℝ) : ℝ[X] :=
  C (-2 / (h - l)) * X + C (1 + 2 * l / (h - l))

theorem coordinate_degree_lc (hl : l < h) :
    (coordinate l h).natDegree = 1 ∧ (coordinate l h).leadingCoeff = -2 / (h - l) := by
  have hd := natDegree_C_mul_X (-2 / (h - l)) (by exact div_ne_zero (by norm_num) (sub_ne_zero.mpr hl.ne'))
  have hlt : (C (1 + 2 * l / (h - l))).natDegree < (C (-2 / (h - l)) * X).natDegree := by
    rw [hd, natDegree_C]; exact Nat.zero_lt_one
  unfold coordinate
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt),
    hd, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
  exact ⟨rfl, rfl⟩

theorem coordinate_node (hl : l < h) (j : Fin n) :
    (coordinate l h).eval (node l h n j) = cos (angle n j) := by
  have hd := sub_ne_zero.mpr hl.ne'
  simp only [coordinate, node, eval_add, eval_mul, eval_C, eval_X]
  field_simp
  ring

theorem coordinate_mem (hl : l < h) (hx : x ∈ Icc l h) :
    (coordinate l h).eval x ∈ Icc (-1) 1 := by
  have hd := sub_pos.mpr hl
  have he : (coordinate l h).eval x = 1 - 2 * (x - l) / (h - l) := by
    simp only [coordinate, eval_add, eval_mul, eval_C, eval_X]
    ring
  have hu : 2 * (x - l) / (h - l) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith [hx.2])
  have hv : 0 ≤ 2 * (x - l) / (h - l) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.1)) hd.le
  rw [he]
  constructor <;> linarith

def nodal (l h : ℝ) (n : ℕ) : ℝ[X] :=
  C (2 * ((h - l) / (-4)) ^ n) * (firstKind n).comp (coordinate l h)

theorem nodal_degree_monic (hl : l < h) (hn : 0 < n) :
    (nodal l h n).natDegree = n ∧ (nodal l h n).Monic := by
  obtain ⟨hcd, hcl⟩ := coordinate_degree_lc hl
  obtain ⟨htd, htl⟩ := firstKind_degree_lc n
  have hd := sub_ne_zero.mpr hl.ne'
  have hk : 2 * ((h - l) / (-4)) ^ n ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (div_ne_zero hd (by norm_num)))
  unfold nodal
  constructor
  · rw [natDegree_C_mul hk, natDegree_comp, htd, hcd, mul_one]
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hcd]; decide),
      htl, htd, hcl]
    have hpow : (2 : ℝ) * 2 ^ (n - 1) = 2 ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    calc
      _ = (2 * (2 : ℝ) ^ (n - 1)) * ((h - l) / (-4)) ^ n * (-2 / (h - l)) ^ n := by ring
      _ = 1 := by
        rw [hpow, ← mul_pow, ← mul_pow, show (2 : ℝ) * ((h - l) / (-4)) * (-2 / (h - l)) = 1
          by field_simp; ring, one_pow]

theorem nodal_node (hl : l < h) (j : Fin n) : (nodal l h n).eval (node l h n j) = 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have he : (n : ℝ) * angle n j = π / 2 + (j.val : ℝ) * π := by
    unfold angle
    field_simp
    ring
  rw [nodal, eval_mul, eval_comp, coordinate_node hl, firstKind_cos, he, cos_add_nat_mul_pi,
    cos_pi_div_two, mul_zero, mul_zero]

theorem nodal_bound (hl : l < h) (n : ℕ) (hx : x ∈ Icc l h) :
    |(nodal l h n).eval x| ≤ 2 * ((h - l) / 4) ^ n := by
  rw [nodal, eval_mul, eval_C, eval_comp, abs_mul, abs_mul, abs_pow, abs_div,
    abs_of_pos (sub_pos.mpr hl), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by have := sub_pos.mpr hl; positivity)
    (firstKind_bound n (coordinate_mem hl hx))

end Unified.Local19
