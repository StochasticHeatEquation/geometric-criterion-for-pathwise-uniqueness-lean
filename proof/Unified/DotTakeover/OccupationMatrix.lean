import Unified.DotTakeover.OccupationSeries
noncomputable section
open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation

theorem shifted_lag_sum {J j : ℕ} (hj : j<J) {a η Δ : ℝ} (ha : 1 ≤ a)
    (hη : 0 < η) (hΔ : Δ=η^(1/a)) :
    (∑ l ∈ Finset.range J, if j<l then η*((↑(l-j):ℝ)*Δ)^(-a) else 0)
      ≤ 1+Real.log J := by
  let f := fun i : ℕ => η*((i:ℝ)*Δ)^(-a)
  have he : (∑ l ∈ (Finset.range J).filter (fun l => j<l), f (l-j)) =
      ∑ i ∈ Finset.Icc 1 (J-(j+1)), f i := by
    apply Finset.sum_bij (fun l _ => l-j)
    · intro l hl
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc] at hl ⊢
      omega
    · intro l₁ hl₁ l₂ hl₂ he
      simp only [Finset.mem_filter,Finset.mem_range] at hl₁ hl₂
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨i+j,?_,by omega⟩
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    · intro l hl; rfl
  change (∑ l ∈ Finset.range J, if j<l then f (l-j) else 0) ≤ _
  rw [← Finset.sum_filter,he]
  apply le_trans ?_ (lag_weight J ha hη hΔ)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi hin
    unfold f
    exact mul_nonneg hη.le (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΔ.symm ▸ (Real.rpow_pos_of_pos hη _).le)) _)

theorem occupation_triangular {J : ℕ} (hJ : 0 < J) (M : ℕ → ℕ → ℝ) (W P : ℕ → ℝ)
    {a η Δ A R e : ℝ} (ha : 1 ≤ a) (hη : 0 < η) (hΔ : Δ=η^(1/a))
    (hA : 0 ≤ A) (hR : 0 ≤ R) (he : 0 ≤ e)
    (hW : ∀ j<J, 0 ≤ W j) (hP : ∀ j<J, 0 ≤ P j)
    (hPsum : (∑ j ∈ Finset.range J, P j) ≤ 1)
    (hdiag : ∀ j<J, M j j ≤ W j)
    (hoff : ∀ j l, j<l → l<J → M j l ≤ A*(η*((↑(l-j):ℝ)*Δ)^(-a))*W j+R*P j+e) :
    (∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J, if j≤l then M j l else 0) ≤
      (1+A*(1+Real.log J))*(∑ j ∈ Finset.range J, W j)+J*R+(J:ℝ)^2*e := by
  classical
  have hrow (j : ℕ) (hj : j<J) :
      (∑ l ∈ Finset.range J, if j≤l then M j l else 0) ≤
        (1+A*(1+Real.log J))*W j+J*R*P j+J*e := by
    let f := fun l : ℕ => if j<l then η*((↑(l-j):ℝ)*Δ)^(-a) else 0
    have hh : (∑ l ∈ Finset.range J, if j≤l then M j l else 0) ≤
        ∑ l ∈ Finset.range J, ((if l=j then W j else 0)+A*f l*W j+(R*P j+e)) := by
      apply Finset.sum_le_sum
      intro l hl
      have hl' := Finset.mem_range.mp hl
      rcases lt_trichotomy l j with h|h|h
      · simp [show ¬j≤l from not_le.mpr h,h.ne,show ¬j<l from not_lt.mpr h.le,f]
        exact add_nonneg (mul_nonneg hR (hP j hj)) he
      · subst l
        simp [f]
        linarith [hdiag j hj,mul_nonneg hR (hP j hj)]
      · simp only [if_pos h.le,if_neg h.ne',f,if_pos h,zero_add]
        exact (hoff j l h hl').trans_eq (by ring)
    have hd : (∑ l ∈ Finset.range J, if l=j then W j else 0) = W j := by
      rw [Finset.sum_eq_single j (fun l hl h => by simp [h]) (by simp [hj]),if_pos rfl]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,hd] at hh
    have hF : (∑ l ∈ Finset.range J, A*f l*W j) = A*W j*(∑ l ∈ Finset.range J, f l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl; ring
    rw [hF] at hh
    have hl := shifted_lag_sum hj ha hη hΔ
    have hq := mul_le_mul_of_nonneg_left hl (mul_nonneg hA (hW j hj))
    change A*W j*(∑ l ∈ Finset.range J, f l) ≤ _ at hq
    linarith only [hh,hq]
  calc
    _ ≤ ∑ j ∈ Finset.range J, ((1+A*(1+Real.log J))*W j+J*R*P j+J*e) :=
      Finset.sum_le_sum fun j hj => hrow j (Finset.mem_range.mp hj)
    _ = (1+A*(1+Real.log J))*(∑ j ∈ Finset.range J, W j)+J*R*(∑ j ∈ Finset.range J, P j)+(J:ℝ)^2*e := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hPsum (mul_nonneg (Nat.cast_nonneg J) hR)
      have h' : (J:ℝ)*R*(∑ j ∈ Finset.range J, P j) ≤ (J:ℝ)*R := by simpa only [mul_one] using h
      exact add_le_add (add_le_add le_rfl h') le_rfl

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.shifted_lag_sum
#print axioms Unified.DotTakeover.Occupation.occupation_triangular

