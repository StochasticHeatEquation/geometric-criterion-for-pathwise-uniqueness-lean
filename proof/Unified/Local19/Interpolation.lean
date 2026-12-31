import Unified.Local19.Rolle
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-! Source: 25b7dffd, cert-chebyshev-proof.tex.
Identify both polynomial derivatives and then apply Rolle to the error
minus a multiple of the monic nodal polynomial. -/

open Polynomial Finset Filter
open Set (Icc Ioo)
open scoped Topology

namespace Unified.Local19

private theorem eval_analytic (P : ℝ[X]) (x : ℝ) :
    AnalyticAt ℝ (fun y => P.eval y) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact analyticAt_const.mul (analyticAt_id.pow n)

private theorem eval_hasDeriv (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun y => P.eval y) (P.derivative.eval x) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, map_add]
    exact hp.add hq
  | monomial n a =>
    simpa [derivative_monomial, mul_assoc] using! (hasDerivAt_pow n x).const_mul a

theorem iteratedDeriv_eval (P : ℝ[X]) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => P.eval y) x = (derivative^[n] P).eval x := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have h : deriv (fun y => P.eval y) = fun y => P.derivative.eval y :=
      funext fun y => (eval_hasDeriv P y).deriv
    rw [iteratedDeriv_succ', h, Function.iterate_succ_apply, ih]

theorem iteratedDeriv_monic {Q : ℝ[X]} (hQ : Q.Monic) {n : ℕ} (hd : Q.natDegree = n)
    (x : ℝ) : iteratedDeriv n (fun y => Q.eval y) x = n.factorial := by
  have he : derivative^[n] Q = C (n.factorial : ℝ) := by
    ext k
    rw [coeff_iterate_derivative]
    cases k with
    | zero =>
      have hcoeff : Q.coeff n = 1 := by rw [← hd]; exact hQ.coeff_natDegree
      simp [Nat.descFactorial_self, hcoeff]
    | succ k =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  rw [iteratedDeriv_eval, he, eval_C]

variable {l h x b A : ℝ} {n : ℕ} {f : ℝ → ℝ} {v : Fin n → ℝ}

/-- At a node both sides vanish. Off the nodes, the extra zero at x
gives exactly n applications of Rolle, including when n = 1. -/
theorem interpolation_remainder (hl : l < h) (hn : 0 < n)
    (hv : Function.Injective v) (hvI : ∀ i, v i ∈ Icc l h)
    (hc : ContinuousOn f (Icc l h)) (hd : ∀ y ∈ Ioo l h, AnalyticAt ℝ f y)
    {P Q : ℝ[X]} (hpdeg : P.natDegree < n) (hp : ∀ i, P.eval (v i) = f (v i))
    (hqm : Q.Monic) (hqdeg : Q.natDegree = n) (hq : ∀ i, Q.eval (v i) = 0)
    (hx : x ∈ Icc l h) :
    ∃ ξ ∈ Ioo l h, f x - P.eval x =
      iteratedDeriv n f ξ / n.factorial * Q.eval x := by
  have card : (Finset.univ.image v).card = n := by rw [Finset.card_image_of_injective _ hv]; simp
  by_cases hnode : x ∈ Finset.univ.image v
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hnode
    obtain ⟨ξ, hξ⟩ := exists_between hl
    exact ⟨ξ, hξ, by rw [hp i, hq i, sub_self, mul_zero]⟩
  have hq0 : Q.eval x ≠ 0 := by
    have he : Q.roots = (Finset.univ.image v).val := by
      refine roots_eq_of_natDegree_le_card_of_ne_zero ?_ (by rw [hqdeg, card]) hqm.ne_zero
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact hq i
    intro e
    have hm := (Polynomial.mem_roots hqm.ne_zero).mpr (show Q.IsRoot x from e)
    rw [he] at hm
    exact hnode hm
  let c := (f x - P.eval x) / Q.eval x
  let g := fun y => f y - P.eval y - c * Q.eval y
  have hcx : c * Q.eval x = f x - P.eval x := div_mul_cancel₀ _ hq0
  have hcg : ContinuousOn g (Icc l h) :=
    (hc.sub P.continuousOn).sub (continuousOn_const.mul Q.continuousOn)
  have hdg (y) (hy : y ∈ Ioo l h) : AnalyticAt ℝ g y :=
    ((hd y hy).sub (eval_analytic P y)).sub (analyticAt_const.mul (eval_analytic Q y))
  let s := insert x (Finset.univ.image v)
  have hcard : s.card = n + 1 := by
    unfold s
    rw [card_insert_of_notMem hnode, card]
  have hmem (y) (hy : y ∈ s) : y ∈ Icc l h := by
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact hvI i
  have hzero (y) (hy : y ∈ s) : g y = 0 := by
    rcases mem_insert.mp hy with rfl | hy
    · exact sub_eq_zero.mpr hcx.symm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    simp only [g, hp i, hq i, sub_self, mul_zero]
  obtain ⟨ξ, hξ, he⟩ := iterated_rolle hn hcg hdg s hcard hmem hzero
  have hpder : iteratedDeriv n (fun y => P.eval y) ξ = 0 := by
    rw [iteratedDeriv_eval, iterate_derivative_eq_zero hpdeg, eval_zero]
  have hfd : ContDiffAt ℝ n (fun y => f y - P.eval y) ξ :=
    ((hd ξ hξ).sub (eval_analytic P ξ)).contDiffAt
  have hqd : ContDiffAt ℝ n (fun y => c * Q.eval y) ξ :=
    ((analyticAt_const (v := c)).mul (eval_analytic Q ξ)).contDiffAt
  dsimp only [g] at he
  rw [iteratedDeriv_fun_sub hfd hqd,
    iteratedDeriv_fun_sub (hd ξ hξ).contDiffAt (eval_analytic P ξ).contDiffAt, hpder,
    sub_zero, iteratedDeriv_const_mul_field, iteratedDeriv_monic hqm hqdeg] at he
  have hdiv : iteratedDeriv n f ξ / n.factorial = c :=
    (div_eq_iff (by positivity : (n.factorial : ℝ) ≠ 0)).mpr (sub_eq_zero.mp he)
  exact ⟨ξ, hξ, by rw [hdiv]; exact hcx.symm⟩

end Unified.Local19
