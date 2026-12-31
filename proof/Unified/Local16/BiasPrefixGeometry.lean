import Unified.Local16.PrefixClockAlgebra
import Unified.Local16.V20LogProduct09
import Mathlib.Analysis.SpecificLimits.Normed
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16

theorem shifted_prefix {H : ℕ → ℝ} {J n m : ℕ} {C U : ℝ}
    (hn : n ≤ J) (hH : ∀ l, 0 ≤ H l)
    (pref : ∀ l ≤ J, ∑ i ∈ Ioc 0 l, H i ≤ C*(l+1+U))
    (hC : 0 ≤ C) :
    ∑ i ∈ Ioc 0 n, (if i+m ≤ J then H (i+m) else 0) ≤ C*(n+m+1+U) := by
  let T := (Ioc 0 n).filter (fun i => i+m ≤ J)
  have e : (∑ i ∈ Ioc 0 n, (if i+m ≤ J then H (i+m) else 0)) =
      ∑ i ∈ T, H (i+m) := by rw [Finset.sum_filter]
  have e' : (∑ i ∈ T, H (i+m)) = ∑ l ∈ T.image (fun i => i+m), H l := by
    rw [Finset.sum_image]
    intro i hi j hj h
    change i+m = j+m at h
    omega
  have sub : T.image (fun i => i+m) ⊆ Ioc 0 (min J (n+m)) := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi
    exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hi₁).1; omega,le_min hi₂ (Nat.add_le_add_right (mem_Ioc.mp hi₁).2 _)⟩
  rw [e,e']
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun l _ _ => hH l)).trans ((pref _ (min_le_left _ _)).trans ?_)
  apply mul_le_mul_of_nonneg_left _ hC
  have h : ((min J (n+m):ℕ):ℝ) ≤ ((n+m:ℕ):ℝ) := by exact_mod_cast min_le_right J (n+m)
  exact add_le_add_left (add_le_add_left (h.trans_eq (Nat.cast_add n m)) 1) U

theorem geom_prefix {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {J n : ℕ} {H : ℕ → ℝ} {C U : ℝ},
      n ≤ J → 0 ≤ C → 0 ≤ U → (∀ l, 0 ≤ H l) →
      (∀ l ≤ J, ∑ i ∈ Ioc 0 l, H i ≤ C*(l+1+U)) →
      (∑ i ∈ Ioc 0 n, ∑ l ∈ Ioc i J, r^(l-i)*H l) ≤ C*G*(n+1+U) := by
  let G := ∑' m : ℕ, ((m:ℝ)+1)*r^m
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr'
  have s₁ : Summable (fun m : ℕ => (m:ℝ)*r^m) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hn
  have s₂ : Summable (fun m : ℕ => r^m) := summable_geometric_of_lt_one hr hr'
  have sm : Summable (fun m : ℕ => ((m:ℝ)+1)*r^m) := by
    convert s₁.add s₂ using 1
    funext m; ring
  refine ⟨G,tsum_nonneg fun _ => by positivity,?_⟩
  intro J n H C U hJ hC hU hH pref
  have hi (i : ℕ) (hi : i ∈ Ioc 0 n) :
      ∑ l ∈ Ioc i J, r^(l-i)*H l ≤ ∑ m ∈ Ioc 0 J, r^m*(if i+m ≤ J then H (i+m) else 0) := by
    have eq : ∑ l ∈ Ioc i J, r^(l-i)*H l =
        ∑ m ∈ (Ioc i J).image (fun l => l-i), r^m*(if i+m ≤ J then H (i+m) else 0) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro l hl
        have h := mem_Ioc.mp hl
        have e : i+(l-i) = l := by omega
        rw [e,if_pos h.2]
      · intro l hl k hk e
        have h₁ := (mem_Ioc.mp hl).1
        have h₂ := (mem_Ioc.mp hk).1
        change l-i = k-i at e
        omega
    rw [eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hm
      have hh := mem_Ioc.mp hl
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro m hm _
      apply mul_nonneg (pow_nonneg hr _)
      split <;> simp_all [hH]
  calc
    _ ≤ ∑ i ∈ Ioc 0 n, ∑ m ∈ Ioc 0 J, r^m*(if i+m ≤ J then H (i+m) else 0) := Finset.sum_le_sum hi
    _ = ∑ m ∈ Ioc 0 J, r^m * ∑ i ∈ Ioc 0 n, (if i+m ≤ J then H (i+m) else 0) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ m ∈ Ioc 0 J, r^m*(C*(n+m+1+U)) := Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (shifted_prefix hJ hH pref hC) (pow_nonneg hr _)
    _ ≤ ∑ m ∈ Ioc 0 J, (C*(n+1+U))*(((m:ℝ)+1)*r^m) := by
      apply Finset.sum_le_sum; intro m hm
      have h : C*(n+m+1+U) ≤ (C*(n+1+U))*(m+1) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC
        nlinarith only [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (Nat.cast_nonneg m : (0:ℝ) ≤ m),mul_nonneg hU (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      exact (mul_le_mul_of_nonneg_left h (pow_nonneg hr _)).trans_eq (by ring)
    _ = (C*(n+1+U))*(∑ m ∈ Ioc 0 J, ((m:ℝ)+1)*r^m) := by rw [Finset.mul_sum]
    _ ≤ (C*(n+1+U))*G := mul_le_mul_of_nonneg_left (sm.sum_le_tsum _ (fun m _ => by positivity)) (by positivity)
    _ = _ := by ring

end Unified.Local16
#print axioms Unified.Local16.geom_prefix
