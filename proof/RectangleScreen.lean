import Mathlib

open MeasureTheory Finset
open scoped NNReal
noncomputable section
namespace RectangleScreen

variable {ι : Type*} [DecidableEq ι]

-- Equal-time labels may use one another's scores.
def cost (S : Finset ι) (t : ι → ℝ≥0) (k : ι → ι → ℝ) (a : ι → ℝ) (i : ι) :=
  ∑ j ∈ S, if t j ≤ t i then k i j * a j else 0

def keep (S : Finset ι) (t : ι → ℝ≥0) (k : ι → ι → ℝ) (a : ι → ℝ)
    (L : ℝ) (i : ι) := if cost S t k a i ≤ L then a i else 0

theorem causal {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m)
    (S : Finset ι) (t : ι → ℝ≥0) (k : ι → ι → ℝ) (a : ι → Ω → ℝ)
    (ha : ∀ j, Measurable[F (t j)] (a j)) (L : ℝ) (i : ι) :
    Measurable[F (t i)] (fun w => keep S t k (fun j => a j w) L i) := by
  have h : Measurable[F (t i)] (fun w => cost S t k (fun j => a j w) i) := by
    unfold cost
    apply Finset.measurable_fun_sum
    intro j _
    by_cases hj : t j ≤ t i
    · simp only [if_pos hj]
      exact measurable_const.mul ((ha j).mono (F.mono hj) le_rfl)
    · simp only [if_neg hj]
      exact measurable_const
  unfold keep
  exact Measurable.ite (measurableSet_le h measurable_const) (ha i) measurable_const

variable {S : Finset ι} {t : ι → ℝ≥0} {k : ι → ι → ℝ} {a : ι → ℝ} {L : ℝ}

theorem loss (hk : ∀ i j, 0 ≤ k i j) (ha : ∀ j, 0 ≤ a j)  :
    L * ((∑ i ∈ S, a i) - ∑ i ∈ S, keep S t k a L i) ≤
      ∑ i ∈ S, a i * cost S t k a i := by
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  have hc : 0 ≤ cost S t k a i := by
    apply sum_nonneg
    intro j _
    split
    · exact mul_nonneg (hk i j) (ha j)
    · exact le_rfl
  unfold keep
  split
  · simpa using mul_nonneg (ha i) hc
  · rw [sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (ha i)

-- For a ball of radius R use D = (2R)^β and
-- k i j = max (sqrt h) (distance i j) raised to -β.
theorem ball (U : Finset ι) (hu : U ⊆ S) (ha : ∀ j, 0 ≤ a j)
    (hk : ∀ i j, 0 ≤ k i j) (hl : 0 ≤ L) {D : ℝ} (hd : 0 ≤ D)
    (hball : ∀ i ∈ U, ∀ j ∈ U, 1 ≤ D * k i j) :
    ∑ i ∈ U, keep S t k a L i ≤ D * L := by
  let A := U.filter (fun i => cost S t k a i ≤ L)
  have hsum : ∑ i ∈ U, keep S t k a L i = ∑ i ∈ A, a i := by
    simp only [A, sum_filter, keep]
  rw [hsum]
  rcases A.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    exact mul_nonneg hd hl
  obtain ⟨i, hi, hmax⟩ := exists_max_image A t h
  have hi' := mem_filter.mp hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi'.2 hd)
  unfold cost
  rw [mul_sum]
  have sub : A ⊆ S := (filter_subset _ U).trans hu
  refine le_trans (b := ∑ j ∈ A, D * (if t j ≤ t i then k i j * a j else 0))
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sub ?_)
  · intro j hj
    rw [if_pos (hmax j hj), ← mul_assoc]
    exact le_mul_of_one_le_left (ha j) (hball i hi'.1 j (mem_filter.mp hj).1)
  · intro j _ _
    apply mul_nonneg hd
    split
    · exact mul_nonneg (hk i j) (ha j)
    · exact le_rfl

#print axioms causal
#print axioms loss
#print axioms ball
end RectangleScreen
