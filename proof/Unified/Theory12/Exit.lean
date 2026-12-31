import Unified.Theory12.Walk

/-! An exit estimate by a discrete quadratic barrier, without an optional
stopping assumption. Distances in the barrier are measured in lattice sites. -/
noncomputable section
open scoped Classical
open Real Filter Topology
namespace Unified.Theory12

theorem walk_exterior (D : Set ℤ) (n : ℕ) (i j : ℤ) (h : i ∉ D ∨ j ∉ D) :
    walk D n i j = 0 := by
  induction n generalizing i with
  | zero =>
    by_cases he : j = i
    · subst j
      simp [walk, show i ∉ D by tauto]
    · simp [walk, he]
  | succ n ih =>
    rcases h with hi | hj
    · simp [walk, step, hi]
    · simp [walk, step, ih _ (.inr hj)]

theorem kernel_exterior (D : Set ℤ) (l t : ℝ) (i j : ℤ) (h : i ∉ D ∨ j ∉ D) :
    kernel D l t i j = 0 := by
  simp [kernel, prob, walk_exterior D _ i j h]

theorem prob_nonneg {a : ℝ} (ha : 0 ≤ a) (D : Set ℤ) (i j : ℤ) :
    0 ≤ prob D a i j :=
  tsum_nonneg fun n => mul_nonneg (clock_nonneg ha n) (walk_nonneg _ _ _ _)

theorem prob_le_free {a : ℝ} (ha : 0 ≤ a) (D : Set ℤ) (i j : ℤ) :
    prob D a i j ≤ prob Set.univ a i j := by
  exact ((joint ha D i).prod_symm.prod_factor j).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (walk_le_free D n i j) (clock_nonneg ha n))
    ((free_joint ha i).prod_symm.prod_factor j)

theorem mass_le_one {a : ℝ} (ha : 0 ≤ a) (D : Set ℤ) (i : ℤ) :
    (∑' j, prob D a i j) ≤ 1 := by
  exact ((prob_mass ha D i).summable.tsum_le_tsum (prob_le_free ha D i)
    (free_mass ha i).summable).trans_eq (free_mass ha i).tsum_eq

theorem clock_mean (a : ℝ) : HasSum (fun n => clock a n * (n:ℝ)) a := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  have h := (clock_mass a).mul_left a
  rw [mul_one] at h
  refine h.congr_fun ?_
  intro n
  simp only [clock, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hne : ((↑(n+1 : ℕ)) : ℝ) ≠ 0 := by positivity
  field_simp

theorem barrier (D : Set ℤ) (c R : ℝ)
    (hD : ∀ k : ℤ, k ∉ D → R^2 ≤ ((k:ℝ)-c)^2) (n : ℕ) (i : ℤ) :
    R^2 * (1 - survival D n i) ≤ ((i:ℝ)-c)^2 + n := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i ∈ D
    · simp [survival, hi, sq_nonneg]
    · simpa [survival, hi] using hD i hi
  | succ n ih =>
    by_cases hi : i ∈ D
    · have h₁ := ih (i+1)
      have h₂ := ih (i-1)
      rw [survival, step, ite_eq_left hi]
      push_cast at *
      linarith
    · rw [survival, step, ite_eq_right hi, sub_zero, mul_one]
      exact (hD i hi).trans (le_add_of_nonneg_right (by positivity))

theorem exit_estimate {a : ℝ} (ha : 0 ≤ a) (D : Set ℤ) (i : ℤ) (R : ℝ)
    (hD : ∀ k : ℤ, k ∉ D → R^2 ≤ ((k:ℝ)-i)^2) :
    R^2 * (1 - ∑' j, prob D a i j) ≤ a := by
  have hs : Summable (fun n => clock a n * survival D n i) := by
    have h := (joint ha D i).prod
    simpa only [tsum_mul_left, (walk_mass D _ i).tsum_eq] using h
  rw [(prob_mass ha D i).tsum_eq]
  have h := ((clock_mass a).sub hs.hasSum).mul_left (R^2)
  refine hasSum_le ?_ h (clock_mean a)
  intro n
  have b := barrier D i R hD n i
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at b
  linarith only [mul_le_mul_of_nonneg_left b (clock_nonneg ha n)]

theorem point_loss {a : ℝ} (ha : 0 ≤ a) (D : Set ℤ) (i j : ℤ) :
    prob Set.univ a i j - prob D a i j ≤ 1 - ∑' k, prob D a i k := by
  have h := (free_mass ha i).sub (prob_mass ha D i).summable.hasSum
  exact (h.summable.le_tsum j (fun k _ => sub_nonneg.mpr (prob_le_free ha D i k))).trans_eq
    h.tsum_eq

def box (n : ℕ) : Set ℤ := Set.Ico (-((n:ℤ)^2)) ((n:ℤ)^2)
def cell (n : ℕ) (y : ℝ) : ℤ := ⌊(n:ℝ)*y⌋
def density (D : Set ℤ) (n : ℕ) (t x y : ℝ) :=
  kernel D (1/n) t (cell n y) (cell n x)

theorem cell_mem_box {n : ℕ} (hn : 0 < n) (y : ℝ) :
    cell n y ∈ box n ↔ -(n:ℝ) ≤ y ∧ y < n := by
  rw [box, Set.mem_Ico, cell, Int.le_floor, Int.floor_lt]
  push_cast
  have hp : (0:ℝ) < n := by positivity
  rw [show -((n:ℝ)^2) = n * (-(n:ℝ)) by ring, sq,
    mul_le_mul_iff_right₀ hp, mul_lt_mul_iff_right₀ hp]

theorem density_exterior {n : ℕ} (hn : 0 < n) (t x y : ℝ)
    (h : y ∉ Set.Ico (-(n:ℝ)) (n:ℝ) ∨ x ∉ Set.Ico (-(n:ℝ)) (n:ℝ)) :
    density (box n) n t x y = 0 := by
  apply kernel_exterior
  simpa only [cell_mem_box hn, Set.mem_Ico] using h

theorem box_distance {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : |y| ≤ (n:ℝ)/2)
    (k : ℤ) (hk : k ∉ box n) :
    ((n:ℝ)^2/4)^2 ≤ ((k:ℝ)-cell n y)^2 := by
  have h₀ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := Int.floor_le ((n:ℝ)*y)
  have h₂ := Int.lt_floor_add_one ((n:ℝ)*y)
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [← sq_abs ((k:ℝ)-cell n y)]
  apply pow_le_pow_left₀ (by positivity)
  unfold cell
  simp only [box, Set.mem_Ico, not_and_or, not_le, not_lt] at hk
  rcases hk with hk | hk
  · have h : (k:ℝ) < -((n:ℝ)^2) := by exact_mod_cast hk
    nlinarith [neg_le_abs ((k:ℝ)-↑⌊(n:ℝ)*y⌋)]
  · have h : (n:ℝ)^2 ≤ k := by exact_mod_cast hk
    nlinarith [le_abs_self ((k:ℝ)-↑⌊(n:ℝ)*y⌋)]

theorem box_exit {n : ℕ} (hn : 2 ≤ n) {y t : ℝ} (hy : |y| ≤ (n:ℝ)/2) (ht : 0 ≤ t) :
    1 - (∑' j, prob (box n) (t/(1/(n:ℝ))^2) (cell n y) j) ≤ 16*t/(n:ℝ)^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := exit_estimate (div_nonneg ht (sq_nonneg (1/(n:ℝ)))) (box n)
    (cell n y) ((n:ℝ)^2/4) (box_distance hn hy)
  apply (mul_le_mul_iff_right₀ (show 0 < ((n:ℝ)^2/4)^2 by positivity)).mp
  refine h.trans_eq ?_
  field_simp
  ring

theorem density_loss {n : ℕ} (hn : 2 ≤ n) {y t : ℝ} (hy : |y| ≤ (n:ℝ)/2) (ht : 0 ≤ t)
    (x : ℝ) :
    |density (box n) n t x y - density Set.univ n t x y| ≤ 16*t/(n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha := div_nonneg ht (sq_nonneg (1/(n:ℝ)))
  unfold density kernel
  rw [← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 1/n by positivity),
    abs_of_nonpos (sub_nonpos.mpr (prob_le_free ha (box n) (cell n y) (cell n x))), neg_sub]
  refine (div_le_div_of_nonneg_right
    ((point_loss ha (box n) (cell n y) (cell n x)).trans (box_exit hn hy ht))
    (by positivity : (0:ℝ) ≤ 1/n)).trans_eq ?_
  field_simp

end Unified.Theory12
