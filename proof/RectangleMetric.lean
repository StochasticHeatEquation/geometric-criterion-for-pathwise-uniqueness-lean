import RectangleScreen

open MeasureTheory Finset Real
open scoped NNReal
noncomputable section
namespace RectangleScreen
variable {ι : Type*} [DecidableEq ι]

def d (t : ι → ℝ≥0) (x : ι → ℝ) (i j : ι) :=
  max |x i - x j| (√|(t i : ℝ) - t j|)

def kernel (t : ι → ℝ≥0) (x : ι → ℝ) (h β : ℝ) (i j : ι) :=
  (max (√h) (d t x i j))^(-β)

theorem near (t : ι → ℝ≥0) (x : ι → ℝ) {h β R : ℝ} (hh : 0 < h) (hb : 0 ≤ β)
    (hr : √h ≤ R) (e i j : ι) (hi : d t x e i ≤ R) (hj : d t x e j ≤ R) :
    1 ≤ (2*R)^β * kernel t x h β i j := by
  have hp := (sqrt_pos.mpr hh).trans_le hr
  obtain ⟨ix,it⟩ := max_le_iff.mp hi
  obtain ⟨jx,jt⟩ := max_le_iff.mp hj
  rw [abs_sub_comm] at ix
  have ht : √|(t i:ℝ) - t j| ≤ 2*R := by
    have u := (sqrt_le_iff.mp it).2
    have v := (sqrt_le_iff.mp jt).2
    rw [abs_sub_comm] at u
    exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith [abs_sub_le (t i:ℝ) (t e) (t j)]⟩
  have hd : max (√h) (d t x i j) ≤ 2*R :=
    max_le (by linarith) (max_le (by linarith [abs_sub_le (x i) (x e) (x j)]) ht)
  have hpos : 0 < max (√h) (d t x i j) := (sqrt_pos.mpr hh).trans_le (le_max_left ..)
  unfold kernel
  rw [rpow_neg hpos.le,← div_eq_mul_inv,one_le_div (by positivity)]
  exact Real.rpow_le_rpow hpos.le hd hb

theorem parabolic (S : Finset ι) (t : ι → ℝ≥0) (x a : ι → ℝ) {h β R L : ℝ}
    (hh : 0 < h) (hb : 0 ≤ β) (hr : √h ≤ R) (hl : 0 ≤ L)
    (ha : ∀ i, 0 ≤ a i) (e : ι) :
    ∑ i ∈ S.filter (fun i => d t x e i ≤ R),
      keep S (fun i => t i - h.toNNReal) (kernel t x h β) a L i ≤ (2:ℝ)^β * L * R^β := by
  have hp := (sqrt_pos.mpr hh).trans_le hr
  rw [mul_right_comm,← Real.mul_rpow (by norm_num) hp.le]
  refine ball _ (filter_subset _ _) ha ?_ hl (by positivity) ?_
  · intro i j
    unfold kernel
    exact rpow_nonneg (le_max_of_le_left (sqrt_nonneg _)) _
  · intro i hi j hj
    exact near t x hh hb hr e i j (mem_filter.mp hi).2 (mem_filter.mp hj).2

#print axioms parabolic
end RectangleScreen
