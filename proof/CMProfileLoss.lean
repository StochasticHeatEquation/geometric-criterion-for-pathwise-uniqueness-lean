import CMProfileGrid

/-! Pointwise majorant for failure of the continuum heat profile.
Use the reversed grid to sum short-window bounds without losing N. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
variable {b k x C A q : ℝ} {N : ℕ}

def lossAt (x k b q : ℝ) (N i : ℕ) (μ ν : FiniteMeasure ℝ) :=
  relativeHeat x k (b^(N-i)) (b^N) μ ν ^ q

theorem lossAt_nonneg (hb : 0 < b) (μ ν : FiniteMeasure ℝ) (i : ℕ) :
    0 ≤ lossAt x k b q N i μ ν := by
  have h : 0 ≤ probe x k (b^(N-i)) (b^N) μ :=
    div_nonneg (HeatStart.nonneg _ _ _) (by positivity)
  unfold lossAt relativeHeat
  dsimp only
  positivity

theorem loss_ge (hb : 0 < b) (μ ν : FiniteMeasure ℝ)
    (i : ℕ) (hi : i ≤ N) :
    max 1 (relativeHeat x k (b^i) (b^N) μ ν) ^ q ≤
      1 + ∑ j ∈ Finset.range (N+1), lossAt x k b q N j μ ν := by
  have hl (j : ℕ) (_ : j ∈ Finset.range (N+1)) :=
    lossAt_nonneg (q:=q) (k:=k) (x:=x) (N:=N) hb μ ν j
  rcases le_total (relativeHeat x k (b^i) (b^N) μ ν) 1 with h|h
  · rw [max_eq_left h,Real.one_rpow]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hl)
  · rw [max_eq_right h]
    have ht := Finset.single_le_sum hl (show N-i ∈ Finset.range (N+1)
      from Finset.mem_range.mpr (by omega))
    unfold lossAt at *
    rw [Nat.sub_sub_self hi] at ht
    exact ht.trans (le_add_of_nonneg_left zero_le_one)

theorem profile_loss (hb : 0 < b) (hb' : b ≤ 1) (hk : 0 ≤ k) (hc : 0 ≤ C)
    (ha : 0 < A) (hq : 0 < q) {μ ν : FiniteMeasure ℝ}
    (hm : gridStart x k b C N μ) (hf : ν ∉ profile (b^N) x k A) :
    A^q ≤ profileCost b k C ^ q *
      (1 + ∑ j ∈ Finset.range (N+1), lossAt x k b q N j μ ν) := by
  have h1 : 0 < scaleCap b k := by unfold scaleCap; positivity
  have h2 : 0 < profileCost b k C := by unfold profileCost; positivity
  by_contra! hh
  apply hf
  rw [← mul_div_cancel₀ A h1.ne']
  apply profile_grid hb hb' hk (by positivity)
  intro i hi
  have hj := mul_le_mul_of_nonneg_left (loss_ge (x:=x) (q:=q) (k:=k) hb μ ν i hi)
    (Real.rpow_nonneg h2.le q)
  have hl := hj.trans_lt hh
  rw [← Real.mul_rpow h2.le (le_max_of_le_left zero_le_one)] at hl
  have hd := (Real.rpow_lt_rpow_iff (show 0 ≤ profileCost b k C *
      max 1 (relativeHeat x k (b^i) (b^N) μ ν) from
      mul_nonneg h2.le (le_max_of_le_left zero_le_one)) ha.le hq).mp hl
  unfold profileCost at hd
  rw [mul_assoc] at hd
  have ho := one_grid_bound (ν:=ν) hb hc hm i hi
  unfold probe at ho
  rw [add_zero] at ho
  exact ho.trans ((le_div_iff₀' h1).mpr hd.le)

theorem geometric_cost {r K : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hk : 0 ≤ K)
    (N : ℕ) : (∑ j ∈ Finset.range (N+1), K * r^j) ≤ K / (1-r) := by
  rw [← Finset.mul_sum,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hk
  rw [← one_div,le_div_iff₀ (by linarith : 0 < 1-r)]
  linarith [geom_sum_mul r (N+1),pow_nonneg hr (N+1)]

end DotCM.Mix
#check @DotCM.Mix.lossAt_nonneg
#print axioms DotCM.Mix.lossAt_nonneg
#check @DotCM.Mix.loss_ge
#print axioms DotCM.Mix.loss_ge
#check @DotCM.Mix.profile_loss
#print axioms DotCM.Mix.profile_loss
#check @DotCM.Mix.geometric_cost
#print axioms DotCM.Mix.geometric_cost
