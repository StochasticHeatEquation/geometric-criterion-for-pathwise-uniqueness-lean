import Unified.Local16.PrefixOrthogonal
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
open SHEUnified.Group09L04

theorem half_geometry {i : ℕ} (S : Finset ℕ) :
    ∑ j ∈ S, (1/2:ℝ)^(max i j - min i j) ≤ 4 := by
  classical
  let S₁ := S.filter (fun j => j ≤ i)
  let S₂ := S.filter (fun j => i < j)
  have e : S₁ ∪ S₂ = S := by
    ext j
    simp only [S₁,S₂,mem_union,mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      exact (le_or_gt j i).elim (fun hj => Or.inl ⟨h,hj⟩) (fun hj => Or.inr ⟨h,hj⟩)
  have hd : Disjoint S₁ S₂ := by
    apply Finset.disjoint_left.mpr
    intro j h₁ h₂
    exact ((mem_filter.mp h₂).2.not_ge ((mem_filter.mp h₁).2))
  have geom : Summable (fun n : ℕ => (1/2:ℝ)^n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have sumle (T : Finset ℕ) : ∑ j ∈ T, (1/2:ℝ)^j ≤ 2 := by
    have h := geom.sum_le_tsum T (fun n _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)] at h
    norm_num at h
    exact h
  have e₁ : ∑ j ∈ S₁, (1/2:ℝ)^(max i j-min i j) = ∑ j ∈ S₁.image (fun j => i-j), (1/2:ℝ)^j := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j hj
      have h := (mem_filter.mp hj).2
      rw [max_eq_left h,min_eq_right h]
    · intro j hj k hk h
      have h₁ := (mem_filter.mp hj).2
      have h₂ := (mem_filter.mp hk).2
      change i-j = i-k at h
      omega
  have e₂ : ∑ j ∈ S₂, (1/2:ℝ)^(max i j-min i j) = ∑ j ∈ S₂.image (fun j => j-i), (1/2:ℝ)^j := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j hj
      have h := (mem_filter.mp hj).2
      rw [max_eq_right h.le,min_eq_left h.le]
    · intro j hj k hk h
      have h₁ := (mem_filter.mp hj).2
      have h₂ := (mem_filter.mp hk).2
      change j-i = k-i at h
      omega
  rw [← e,Finset.sum_union hd,e₁,e₂]
  linarith [sumle (S₁.image (fun j => i-j)),sumle (S₂.image (fun j => j-i))]

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {z : ℕ → Ω → ℝ} {J : ℕ} {C : ℝ}

theorem prefix_covariance_L2 (hc : 0 ≤ C)
    (hp : ∀ i, 1 ≤ i → i ≤ J → MemLp (z i) 2 Q)
    (hb : ∀ i j, 1 ≤ i → i ≤ J → 1 ≤ j → j ≤ J →
      ∫ w, z i w*z j w ∂Q ≤ C*(1/2:ℝ)^(max i j - min i j)) :
    IntervalL2 Q z J (4*C) := by
  intro s t hs ht
  have hmem (i : ℕ) (hi : i ∈ Ioc s t) : MemLp (z i) 2 Q :=
    hp i (by have := (mem_Ioc.mp hi).1; omega) ((mem_Ioc.mp hi).2.trans ht)
  have him (i j : ℕ) (hi : i ∈ Ioc s t) (hj : j ∈ Ioc s t) :
      Integrable (fun w => z i w*z j w) Q := (hmem i hi).integrable_mul (hmem j hj)
  have hf : MemLp (fun w => ∑ i ∈ Ioc s t, z i w) 2 Q := memLp_finsetSum _ hmem
  refine ⟨hf.integrable_sq,?_⟩
  have eq : (fun w => (∑ i ∈ Ioc s t, z i w)^2) =
      (fun w => ∑ i ∈ Ioc s t, ∑ j ∈ Ioc s t, z i w*z j w) := by
    funext w
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  rw [eq,integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj => him i j hi hj))]
  have ee (i : ℕ) (hi : i ∈ Ioc s t) :
      (∫ w, ∑ j ∈ Ioc s t, z i w*z j w ∂Q) ≤ 4*C := by
    rw [integral_finsetSum _ (fun j hj => him i j hi hj)]
    calc
      _ ≤ ∑ j ∈ Ioc s t, C*(1/2:ℝ)^(max i j-min i j) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hb i j (by have := (mem_Ioc.mp hi).1; omega) ((mem_Ioc.mp hi).2.trans ht)
          (by have := (mem_Ioc.mp hj).1; omega) ((mem_Ioc.mp hj).2.trans ht)
      _ ≤ 4*C := by
        rw [← Finset.mul_sum,mul_comm 4 C]
        exact mul_le_mul_of_nonneg_left (half_geometry (Ioc s t)) hc
  calc
    _ ≤ ∑ i ∈ Ioc s t, 4*C := Finset.sum_le_sum ee
    _ = _ := by rw [Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub hs.le]; ring

end Unified.Local16
#print axioms Unified.Local16.prefix_covariance_L2
