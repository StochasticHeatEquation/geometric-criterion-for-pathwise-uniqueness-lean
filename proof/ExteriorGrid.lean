import Mathlib
open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal
noncomputable section
namespace Exterior
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

def h (i : ℕ) : ℝ := (1/2:ℝ)^i
def r (i : ℕ) := √(h i)
def grid (N : ℕ) (t : ℝ≥0) (i : ℕ) :=
  if i ≤ N then t - (h i).toNNReal else t
lemma hp (i : ℕ) : 0 < h i := by unfold h; positivity
lemma rp (i : ℕ) : 0 < r i := Real.sqrt_pos.mpr (hp i)
lemma anti : Antitone h := pow_right_anti₀ (by norm_num) (by norm_num)
lemma mono (N : ℕ) (t : ℝ≥0) : Monotone (grid N t) := by
  intro i j hij
  unfold grid
  split_ifs with a b c
  · exact tsub_le_tsub_left (Real.toNNReal_mono (anti hij)) _
  · exact tsub_le_self
  · omega
  · exact le_rfl

lemma gap {N i : ℕ} {t : ℝ≥0} (hi : i ∈ Icc 3 N) (ht : h 3 ≤ t) :
    (nnDist ((grid N t (i+1)):ℝ) ((grid N t i):ℝ) : ℝ) ≤ (r i)^2 := by
  have a : h i ≤ t := (anti (mem_Icc.mp hi).1).trans ht
  have b : (h i).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr a
  have e : (grid N t i : ℝ) = t - h i := by
    rw [grid,ite_eq_left (mem_Icc.mp hi).2, NNReal.coe_sub b,Real.coe_toNNReal _ (hp i).le]
  have u : (grid N t (i+1) : ℝ) ≤ t := by
    change grid N t (i+1) ≤ t
    unfold grid
    split
    · exact tsub_le_self
    · exact le_rfl
  rw [coe_nnDist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show
    (grid N t i:ℝ) ≤ grid N t (i+1) from mono N t (Nat.le_succ i))),e,r,sq_sqrt (hp i).le]
  linarith

lemma ratio (i : ℕ) : r (i+1) ≤ 3/4 * r i := by
  have a : h (i+1) = h i * (1/2) := pow_succ _ _
  have b : (r (i+1))^2 = h i * (1/2) := (sq_sqrt (hp (i+1)).le).trans a
  have c : (r i)^2 = h i := sq_sqrt (hp i).le
  nlinarith [rp i,hp i]

theorem deterministic {N : ℕ} (hn : 3 ≤ N) (z : ℕ → ℝ) (y L : ℝ)
    (hnear : |z (N+1) - y| < r N) (S : Finset ℕ) (hs : S ⊆ Icc 3 N)
    (hfar : ∀ i ∈ S, L * r i ≤ |z i - y|) (hc : (N:ℝ)/8 < S.card) (hl : 1 < L) :
    (L-1) * N / 32 ≤ ∑ i ∈ Icc 3 N, |z (i+1) - z i| / r i := by
  let x := fun i => |z (N+1) - z i| / r i
  have one (i : ℕ) : x i ≤ 4 * (|z (i+1)-z i|/r i) + (3*x (i+1)-3*x i) := by
    have b : 0 ≤ x (i+1) := div_nonneg (abs_nonneg _) (rp _).le
    have e : x (i+1) * r (i+1) = |z (N+1) - z (i+1)| := div_mul_cancel₀ _ (rp _).ne'
    have a : x i ≤ (3/4)*x (i+1) + |z (i+1)-z i|/r i := by
      change _ / r i ≤ _
      rw [div_le_iff₀ (rp i),add_mul,div_mul_cancel₀ _ (rp i).ne']
      nlinarith [abs_sub_le (z (N+1)) (z (i+1)) (z i),mul_le_mul_of_nonneg_left (ratio i) b]
    linarith
  have hsum := sum_le_sum (s:=Icc 3 N) (fun i _ => one i)
  rw [sum_add_distrib,← mul_sum,sum_Icc_sub hn (fun i => 3*x i)] at hsum
  have hx : x (N+1) = 0 := by simp [x]
  have h3 : 0 ≤ x 3 := div_nonneg (abs_nonneg _) (rp _).le
  have lower : ∑ _i ∈ S, (L-1) ≤ ∑ i ∈ Icc 3 N, x i := by
    refine (sum_le_sum (s:=S) (g:=x) ?_).trans (sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => div_nonneg (abs_nonneg _) (rp _).le))
    intro i hi
    apply (le_div_iff₀ (rp i)).mpr
    have hri : r N ≤ r i := sqrt_le_sqrt (anti (mem_Icc.mp (hs hi)).2)
    have aa := abs_sub_le (z i) (z (N+1)) y
    rw [abs_sub_comm (z i) (z (N+1))] at aa
    nlinarith [hfar i hi]
  rw [sum_const,nsmul_eq_mul] at lower
  nlinarith [mul_le_mul_of_nonneg_right hc.le (by linarith : 0 ≤ L-1)]

#print axioms deterministic
end Exterior
