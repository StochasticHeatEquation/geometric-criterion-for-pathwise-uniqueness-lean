import Unified.Theory04.Lowering
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

noncomputable section
open Polynomial
namespace Unified.Theory04

theorem at_one (n : ℕ) : (rodrigues n).eval 1 = 1 := by
  induction n with
  | zero => simp [rodrigues]
  | succ n ih =>
    have h := congrArg (eval (1 : ℝ)) (raise n)
    simp [ih] at h
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    grind

theorem simple (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1:ℝ) 1)
    (hr : (rodrigues n).eval x = 0) : (derivative (rodrigues n)).eval x ≠ 0 := by
  induction n with
  | zero => simp [rodrigues] at hr
  | succ n ih =>
    intro hd
    have h := congrArg (eval x) (lowering n)
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    simp [hr, hd, hn] at h
    have hk : x^2 - 1 ≠ 0 := by nlinarith [hx.1, hx.2]
    have g := congrArg (eval x) (raise n)
    simp [hr, h, hk] at g
    exact ih h g

def base (n : ℕ) : ℝ[X] := (X^2-1)^n

theorem vanishes {k n : ℕ} (h : k < n) {x : ℝ} (hx : x^2 = 1) :
    (derivative^[k] (base n)).eval x = 0 := by
  obtain ⟨q,hq⟩ := pow_sub_dvd_iterate_derivative_pow ((X:ℝ[X])^2-1) n k
  unfold base
  rw [hq, eval_mul, eval_pow, eval_sub, eval_pow, eval_X, eval_one, hx, sub_self,
    zero_pow (by omega : n-k ≠ 0), zero_mul]

theorem nonzero_iter {k n : ℕ} (h : k ≤ n) : derivative^[k] (base n) ≠ 0 := by
  intro he
  have hz : derivative^[n] (base n) = 0 := by
    have ha := Function.iterate_add_apply (derivative (R := ℝ)) (n-k) k (base n)
    rw [Nat.sub_add_cancel h, he, iterate_derivative_zero] at ha
    exact ha
  have g := at_one n
  unfold base at hz
  unfold rodrigues at g
  simp [hz] at g

def inner (p : ℝ[X]) := p.roots.toFinset.filter (fun x => x ∈ Set.Ioo (-1:ℝ) 1)

theorem inner_mem {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) :
    x ∈ inner p ↔ p.eval x = 0 ∧ x ∈ Set.Ioo (-1:ℝ) 1 := by
  rw [inner, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot]

theorem many {k n : ℕ} (h : k ≤ n) : k ≤ (inner (derivative^[k] (base n))).card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let p := derivative^[k] (base n)
    let S := insert (-1:ℝ) (insert 1 (inner p))
    have hp : p ≠ 0 := nonzero_iter (by omega : k ≤ n)
    have hd : derivative p ≠ 0 := by
      simpa only [Function.iterate_succ_apply'] using nonzero_iter h
    have aux : ∀ x ∈ S, p.eval x = 0 ∧ x ∈ Set.Icc (-1:ℝ) 1 := by
      intro x hx
      simp only [S, Finset.mem_insert, inner_mem hp] at hx
      rcases hx with rfl|rfl|⟨he,hl,hu⟩
      · exact ⟨vanishes h (by norm_num), by norm_num⟩
      · exact ⟨vanishes h (by norm_num), by norm_num⟩
      · exact ⟨he, hl.le, hu.le⟩
    have hc : S.card ≤ (inner (derivative p)).card + 1 := by
      refine Finset.card_le_of_interleaved fun x hx y hy hxy _ => ?_
      obtain ⟨z, hz, he⟩ := exists_deriv_eq_zero hxy p.continuousOn
        ((aux x hx).1.trans (aux y hy).1.symm)
      rw [p.deriv] at he
      exact ⟨z, (inner_mem hd z).mpr ⟨he, (aux x hx).2.1.trans_lt hz.1,
        hz.2.trans_le (aux y hy).2.2⟩, hz⟩
    have hs : S.card = (inner p).card + 1 + 1 := by
      unfold S
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] <;>
        simp [inner_mem hp] <;> norm_num
    rw [hs] at hc
    have hk : k ≤ (inner p).card := ih (by omega)
    rw [Function.iterate_succ_apply']
    change k+1 ≤ (inner (derivative p)).card
    omega

theorem nodes (n : ℕ) : ∃ t : Fin n → ℝ, Function.Injective t ∧
    ∀ i, (rodrigues n).eval (t i) = 0 ∧ t i ∈ Set.Ioo (-1:ℝ) 1 := by
  obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq (many (le_refl n))
  let e := (Fintype.equivFinOfCardEq (α := ↥S) (by simpa using hc : Fintype.card S = n)).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => ?_⟩
  obtain ⟨hr,hx⟩ := (inner_mem (nonzero_iter (le_refl n)) _).mp (hS (e i).property)
  unfold base at hr
  exact ⟨by rw [rodrigues, eval_mul, hr, mul_zero], hx⟩

#print axioms nodes
#print axioms simple
end Unified.Theory04
