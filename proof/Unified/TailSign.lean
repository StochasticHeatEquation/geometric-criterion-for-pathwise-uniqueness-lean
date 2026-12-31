import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Unified.Tail

variable {ι : Type*} [Fintype ι]

def proj (ε : ι → Bool) (x : ι → ℝ) := ∑ i, (if ε i then (1:ℝ) else -1) * x i


open scoped Classical
private theorem sum_transport {κ : Type*} [Fintype κ] (e : ι ≃ κ) (x : κ → ℝ) (p : ℕ) :
    ∑ ε, (proj ε x)^p = ∑ ε, (proj ε (x ∘ e))^p := by
  rw [← (e.arrowCongr (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun ε _ => ?_
  unfold proj
  rw [← e.sum_comp]
  simp

private theorem sum_split [inst : DecidableEq (Option ι)] (x : Option ι → ℝ) (p : ℕ) :
    ∑ ε, (proj ε x)^p =
      ∑ ε, ((x none + proj ε (x ∘ some))^p + (-x none + proj ε (x ∘ some))^p) := by
  let e : (Option ι → Bool) ≃ Bool × (ι → Bool) := Equiv.piOptionEquivProd
  rw [← e.symm.sum_comp, Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp [proj,Fintype.sum_option,e]

theorem sum_proj_sq (x : ι → ℝ) :
    ∑ ε, (proj ε x)^2 = (Fintype.card (ι → Bool) : ℝ) * ∑ i, (x i)^2 := by
  revert x
  refine Fintype.induction_empty_option (P := fun κ [Fintype κ] => ∀ x : κ → ℝ,
    ∑ ε, (proj ε x)^2 = (Fintype.card (κ → Bool) : ℝ) * ∑ i, (x i)^2) ?_ ?_ ?_ ι
  · intro α β _ e ih x
    let _ := Fintype.ofEquiv β e.symm
    rw [sum_transport e,ih,← e.sum_comp (fun i => (x i)^2),
      Fintype.card_congr (e.arrowCongr (Equiv.refl Bool))]
    rfl
  · intro x; simp [proj]
  · intro α _ ih x
    have he (a b : ℝ) : (a+b)^2 + (-a+b)^2 = 2*a^2 + 2*b^2 := by ring
    rw [sum_split (ι := α) (inst := fun a b => Classical.propDecidable (a=b)) x 2]
    simp_rw [he]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ih,Fintype.sum_option,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_option,Function.comp_apply]
    push_cast
    ring

theorem sum_proj_fourth (x : ι → ℝ) :
    ∑ ε, (proj ε x)^4 ≤ 3 * (Fintype.card (ι → Bool) : ℝ) * (∑ i, (x i)^2)^2 := by
  revert x
  refine Fintype.induction_empty_option (P := fun κ [Fintype κ] => ∀ x : κ → ℝ,
    ∑ ε, (proj ε x)^4 ≤ 3 * (Fintype.card (κ → Bool) : ℝ) * (∑ i, (x i)^2)^2) ?_ ?_ ?_ ι
  · intro α β _ e ih x
    let _ := Fintype.ofEquiv β e.symm
    rw [sum_transport e,← e.sum_comp (fun i => (x i)^2),
      ← Fintype.card_congr (e.arrowCongr (Equiv.refl Bool))]
    exact ih _
  · intro x; simp [proj]
  · intro α _ ih x
    have he (a b : ℝ) : (a+b)^4 + (-a+b)^4 = 2*a^4 + 12*a^2*b^2 + 2*b^4 := by ring
    rw [sum_split (ι := α) (inst := fun a b => Classical.propDecidable (a=b)) x 4]
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum,sum_proj_sq,Fintype.sum_option]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) (by norm_num))) ?_
    have hp : 0 ≤ (Fintype.card (α → Bool) : ℝ) * x none ^ 4 :=
      mul_nonneg (Nat.cast_nonneg _) (by positivity)
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_option,Function.comp_apply] at hp ⊢
    push_cast at hp ⊢
    rw [pow_succ (2:ℝ) (Fintype.card α)]
    ring_nf at hp ⊢; linarith

theorem sign_count {l : ℝ} (x : ι → ℝ) (hl : 0 < l)
    (hx : 2*l < Real.sqrt (∑ i, (x i)^2)) :
    (Fintype.card (ι → Bool) : ℝ) ≤ 16 * ∑ ε, (if l < |proj ε x| then 1 else 0) := by
  let S := ∑ i, (x i)^2
  have hs : (2*l)^2 < S := (Real.lt_sqrt (by positivity)).mp hx
  have hp : 0 < S := (sq_nonneg _).trans_lt hs
  have he (p : ℝ) :
      8*S*p^2 ≤ p^4 + 2*S^2 + 16*S^2*(if l < |p| then (1:ℝ) else 0) := by
    split_ifs with h
    · linarith [sq_nonneg (p^2 - 4*S),sq_nonneg S]
    · have h' : p^2 ≤ l^2 := by nlinarith [abs_nonneg p,sq_abs p,le_of_not_gt h]
      nlinarith [mul_le_mul_of_nonneg_left h' hp.le,mul_lt_mul_of_pos_left hs hp,
        sq_nonneg (p^2)]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun ε _ => he (proj ε x))
  rw [← Finset.mul_sum,sum_proj_sq,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at ht
  have hf := sum_proj_fourth x
  have hn : 0 ≤ (Fintype.card (ι → Bool) : ℝ) * S^2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  unfold S at *
  linarith

end Unified.Tail
