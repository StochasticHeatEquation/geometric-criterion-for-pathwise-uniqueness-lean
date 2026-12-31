import Unified.DotTakeover.Zoom18.OrdinaryImports
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

noncomputable section
open Finset
namespace SHEUnified.Group09

def deficit (J : ℕ) (p : ℝ) (x : ℕ → ℝ) : ℝ :=
  (range (J+1)).sup' ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
    (fun i => max 0 (-x i - p*i))

theorem deficit_ge {J i : ℕ} (p : ℝ) (x : ℕ → ℝ) (hi : i ≤ J) :
    max 0 (-x i - p*i) ≤ deficit J p x :=
  le_sup' (fun n : ℕ => max 0 (-x n - p*n))
    (mem_range.mpr (Nat.lt_succ_of_le hi))

theorem deficit_nn (J : ℕ) (p : ℝ) (x : ℕ → ℝ) : 0 ≤ deficit J p x :=
  (le_max_left _ _).trans (deficit_ge p x (Nat.zero_le J))

def exceptions (E : Finset ℕ) (n : ℕ) : ℝ := ((E ∩ Ioc 0 n).card : ℝ)

theorem exceptions_step (E : Finset ℕ) (n : ℕ) :
    exceptions E (n+1) = exceptions E n + if n+1 ∈ E then 1 else 0 := by
  have e : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
    ext i
    simp only [mem_Ioc,mem_insert]
    omega
  unfold exceptions
  rw [e]
  by_cases h : n+1 ∈ E
  · rw [ite_eq_left h,inter_insert_of_mem h,card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one]
  · rw [ite_eq_right h,inter_insert_of_notMem h,add_zero]

/-- Backward induction compensates the number of exceptions already seen.
No random index is selected and J=0 needs no separate terminal hypothesis. -/
theorem bounded_prefix_deficit {p q G B δ C₀ C₁ : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hg : q+1 < G) (hd : 0 < δ)
    (small : (G+2)*δ < min 1 (min (p/2) (1/4))) (J : ℕ)
    (E : Finset ℕ) (x T μ : ℕ → ℝ) (last : -C₀ ≤ x J)
    (nn : ∀ i, 1 ≤ i → i ≤ J → 0 ≤ μ i)
    (step : ∀ i, 1 ≤ i → i ≤ J → T i - q ≤ x (i-1) - x i)
    (good : ∀ i, 1 ≤ i → i ≤ J → i ∉ E → x i < B → G ≤ μ i)
    (count : ∀ n, 1 ≤ n → n ≤ J →
      exceptions E n ≤ δ * ((n:ℝ)+1+deficit J p x))
    (err : ∀ n, 1 ≤ n → n ≤ J →
      |∑ i ∈ Ioc 0 n, (T i - μ i)| ≤ δ*n+C₁) :
    deficit J p x ≤ 2 * (max 0 C₀ + 2 * max 0 C₁ + max 0 (-B) + q + 2) := by
  let U := deficit J p x
  let R := max 0 C₀ + max 0 C₁ + max 0 (-B) + q + 1
  let a := fun n : ℕ => ∑ i ∈ Ioc 0 n, (T i - μ i)
  have hu : 0 ≤ U := deficit_nn _ _ _
  have g0 : 0 < G := by linarith
  have d1 := (lt_min_iff.mp small).1
  have dp := (lt_min_iff.mp (lt_min_iff.mp small).2).1
  have d4 := (lt_min_iff.mp (lt_min_iff.mp small).2).2
  have d0 : δ < 1 := by nlinarith only [d1,hd,g0]
  have c0 := le_max_right (0:ℝ) C₀
  have c1 := le_max_right (0:ℝ) C₁
  have b0 := le_max_right (0:ℝ) (-B)
  have u0 := le_max_left (0:ℝ) C₀
  have u1 := le_max_left (0:ℝ) C₁
  have ub := le_max_left (0:ℝ) (-B)
  have cnt (n : ℕ) (hn : n ≤ J) : exceptions E n ≤ δ * ((n:ℝ)+1+U) := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [exceptions,Ioc_self,inter_empty,card_empty,Nat.cast_zero]
      positivity
    exact count n h hn
  have noise (n : ℕ) (hn : n ≤ J) : |a n| ≤ δ*n+max 0 C₁ := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [a]
    exact (err n h hn).trans (add_le_add le_rfl c1)
  have relax (n : ℕ) (hn : n ≤ J) :
      -R - G*δ*(1+U) - (G+1)*δ*n + G*exceptions E n ≤ -R - δ*n := by
    linarith only [mul_le_mul_of_nonneg_left (cnt n hn) g0.le]
  have back (n : ℕ) (hn : n ≤ J) :
      -R - G*δ*(1+U) - (G+1)*δ*n + G*exceptions E n ≤ x n + a n := by
    induction hn using Nat.decreasingInduction with
    | self =>
      refine (relax J le_rfl).trans ?_
      unfold R
      linarith only [last,c0,hq,ub,(abs_le.mp (noise J le_rfl)).1]
    | of_succ n hn ih =>
      have add : a (n+1) = a n + (T (n+1) - μ (n+1)) :=
        sum_Ioc_succ_top (Nat.zero_le n) _
      have inc := step (n+1) (by omega) hn
      rw [Nat.add_sub_cancel] at inc
      have un := nn (n+1) (by omega) hn
      by_cases low : x (n+1) < B
      · rw [Nat.cast_succ,exceptions_step] at ih
        have gap : (G+1)*δ < 1 := by linarith
        by_cases bad : n+1 ∈ E
        · rw [ite_eq_left bad] at ih
          linarith only [ih,inc,add,un,hg,gap]
        · rw [ite_eq_right bad] at ih
          linarith only [ih,inc,add,good _ (by omega) hn bad low,hg,gap]
      · refine (relax n (by omega)).trans ?_
        have e := (abs_le.mp (noise (n+1) hn)).1
        rw [Nat.cast_succ] at e
        unfold R
        linarith only [u0,b0,d0,inc,add,un,e,le_of_not_gt low]
  have selfBound : U ≤ R + max 0 C₁ + 1 + U/4 := by
    unfold U deficit
    refine (sup'_le_iff _ _).mpr ?_
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    change max 0 (-x i - p*i) ≤ R + max 0 C₁ + 1 + U/4
    refine max_le ?_ ?_
    · unfold R
      linarith only [hu,hq,u0,u1,ub]
    have en : 0 ≤ exceptions E i := by unfold exceptions; positivity
    have cost : G*δ*(1+U) ≤ 1+U/4 := by
      linarith only [mul_le_mul_of_nonneg_right
        (show G*δ ≤ 1/4 by linarith only [d4,hd]) (show 0 ≤ 1+U by linarith only [hu])]
    have slope := mul_le_mul_of_nonneg_right
      (show (G+2)*δ ≤ p by linarith only [dp,hp]) (Nat.cast_nonneg (α := ℝ) i)
    linarith only [back i hi',cost,slope,mul_nonneg g0.le en,(abs_le.mp (noise i hi')).2]
  change U ≤ _
  unfold R at selfBound
  linarith only [selfBound,hq,u0,u1,ub]

end SHEUnified.Group09

#check SHEUnified.Group09.deficit_ge
#print axioms SHEUnified.Group09.deficit_ge
#check SHEUnified.Group09.bounded_prefix_deficit
#print axioms SHEUnified.Group09.bounded_prefix_deficit
