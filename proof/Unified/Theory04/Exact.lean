import Unified.Theory04.Orthogonal
import Mathlib.Algebra.Polynomial.FieldDivision

noncomputable section
open Polynomial MeasureTheory
namespace Unified.Theory04

attribute [local irreducible] rodrigues

theorem rod_ne (n : ℕ) : rodrigues n ≠ 0 := by
  intro h
  have := at_one n
  simp [h] at this

theorem degree_rod (n : ℕ) : (rodrigues n).natDegree = n := by
  apply le_antisymm
  · unfold rodrigues
    refine (natDegree_C_mul_le ..).trans ((natDegree_iterate_derivative _ _).trans ?_)
    have h : (((X:ℝ[X])^2-1)^n).natDegree ≤ n*2 :=
      natDegree_pow_le_of_le n ((natDegree_sub_le _ _).trans (by simp))
    omega
  · by_contra! h
    obtain ⟨t,ht,hr⟩ := nodes n
    exact rod_ne n (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht
      (fun i => (hr i).1) (by simpa using h))

theorem zero_moment {t : Fin 19 → ℝ} (ht : Function.Injective t)
    (hr : ∀ i, (rodrigues 19).eval (t i) = 0)
    (p : ℝ[X]) (hp : p.natDegree < 38) (he : ∀ i, p.eval (t i) = 0) : J p = 0 := by
  let q := p / rodrigues 19
  have ha : rodrigues 19 * q + p % rodrigues 19 = p := EuclideanDomain.div_add_mod _ _
  have hz : p % rodrigues 19 = 0 := by
    by_contra hn
    apply hn
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht
    · intro i
      have h := congrArg (eval (t i)) ha
      simpa only [eval_add, eval_mul, hr i, zero_mul, zero_add, he i] using h
    · have := natDegree_lt_natDegree hn (Polynomial.degree_mod_lt p (rod_ne 19))
      simpa [degree_rod] using this
  rw [hz, add_zero] at ha
  rw [← ha]
  apply ortho
  by_cases hq : q = 0
  · simp [hq]
  rw [← ha, natDegree_mul (rod_ne _) hq, degree_rod] at hp
  omega

def legendreWeight (t : ℝ) : ℝ := 2 * (1 - t^2) / (19 * (rodrigues 18).eval t)^2

theorem weight_id (x : ℝ) (hr : (rodrigues 19).eval x = 0) :
    D 19 x / (derivative (rodrigues 19)).eval x = legendreWeight x := by
  have hd := det 18 x
  have hl := lowering_eval (j := 19) (by norm_num) x
  norm_num [hr] at hd hl
  have ha : (19 * (rodrigues 18).eval x) * D 19 x = 2 := by linarith
  have hb : (1 - x^2)*(derivative (rodrigues 19)).eval x =
      19 * (rodrigues 18).eval x := by linarith
  have hc : 19 * (rodrigues 18).eval x ≠ 0 := by
    intro h; rw [h, zero_mul] at ha; norm_num at ha
  have he : (derivative (rodrigues 19)).eval x ≠ 0 := by
    intro h; rw [h, mul_zero] at hb; exact hc hb.symm
  rw [legendreWeight, div_eq_div_iff he (pow_ne_zero _ hc)]
  linear_combination (19 * (rodrigues 18).eval x) * ha - 2 * hb

def cardP (x : ℝ) : ℝ[X] :=
  C (((derivative (rodrigues 19)).eval x)⁻¹) * slopeP 19 x

theorem card_J (x : ℝ) (hr : (rodrigues 19).eval x = 0) :
    J (cardP x) = legendreWeight x := by
  rw [cardP, J_scale, mul_comm, ← div_eq_mul_inv]
  exact weight_id x hr

theorem card_self (x : ℝ) (hr : (rodrigues 19).eval x = 0) (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    (cardP x).eval x = 1 := by
  have h := congrArg (eval x) (congrArg derivative (slope_id 19 x))
  simp [derivative_mul] at h
  rw [cardP, eval_mul, eval_C, h, inv_mul_cancel₀ (simple 19 x hx hr)]

theorem card_other (x y : ℝ) (hr : (rodrigues 19).eval x = 0)
    (hy : (rodrigues 19).eval y = 0) (hne : y ≠ x) : (cardP x).eval y = 0 := by
  have h := congrArg (eval y) (slope_id 19 x)
  simp [hr, hy, sub_ne_zero.mpr hne] at h
  rw [cardP, eval_mul, h, mul_zero]

theorem J_sum (s : Finset (Fin 19)) (f : Fin 19 → ℝ[X]) :
    J (∑ i ∈ s, f i) = ∑ i ∈ s, J (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [J]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, J_add, ih]

theorem exact37 {t : Fin 19 → ℝ} (ht : Function.Injective t)
    (hr : ∀ i, (rodrigues 19).eval (t i) = 0)
    (hi : ∀ i, t i ∈ Set.Ioo (-1:ℝ) 1)
    (P : ℝ[X]) (hp : P.natDegree < 38) :
    (∫ s in Set.Ioc (-1 : ℝ) 1, P.eval s) = ∑ i, legendreWeight (t i) * P.eval (t i) := by
  let f := fun i => C (P.eval (t i)) * cardP (t i)
  have hdeg : (∑ i, f i).natDegree ≤ 18 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_C_mul_le ..).trans ((natDegree_C_mul_le ..).trans ?_)
    rw [slopeP, natDegree_divByMonic _ (monic_X_sub_C _), degree_rod, natDegree_X_sub_C]
  have h := zero_moment ht hr (P - ∑ i, f i)
    ((natDegree_sub_le _ _).trans_lt (max_lt hp (by omega))) (by
      intro i
      rw [eval_sub, eval_finsetSum, Finset.sum_eq_single i]
      · simp [f, card_self _ (hr i) (hi i)]
      · intro j _ hji
        simp [f, card_other _ _ (hr j) (hr i) (ht.ne (Ne.symm hji))]
      · simp)
  rw [J_sub, J_sum, sub_eq_zero] at h
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  change J P = _
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by unfold f; rw [J_scale, card_J _ (hr i), mul_comm]

theorem legendre19 : ∃ t : Fin 19 → ℝ,
    (∀ i, (rodrigues 19).eval (t i) = 0) ∧ (∀ i, t i ∈ Set.Ioo (-1:ℝ) 1) ∧
    Function.Injective t ∧ ∀ P : ℝ[X], P.natDegree < 38 →
    (∫ s in Set.Ioc (-1 : ℝ) 1, P.eval s) = ∑ i, legendreWeight (t i) * P.eval (t i) := by
  obtain ⟨t,ht,h⟩ := nodes 19
  exact ⟨t, fun i => (h i).1, fun i => (h i).2, ht,
    exact37 ht (fun i => (h i).1) (fun i => (h i).2)⟩

theorem all_roots {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t)
    (hr : ∀ i, (rodrigues n).eval (t i) = 0) :
    Finset.univ.image t = (rodrigues n).roots.toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots (rod_ne n)]
    exact hr i
  · rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (degree_rod n).le)

theorem weights37 (P : ℝ[X]) (hp : P.natDegree < 38) :
    (∫ s in Set.Ioc (-1 : ℝ) 1, P.eval s) =
      ∑ x ∈ (rodrigues 19).roots.toFinset, legendreWeight x * P.eval x := by
  obtain ⟨t,hr,_,ht,hm⟩ := legendre19
  rw [← all_roots ht hr, Finset.sum_image ht.injOn]
  exact hm P hp

#print axioms all_roots
#print axioms weights37
#print axioms weight_id
#print axioms exact37
#print axioms legendre19
end Unified.Theory04
