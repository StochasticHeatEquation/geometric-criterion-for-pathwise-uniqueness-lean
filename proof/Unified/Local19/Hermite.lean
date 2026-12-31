import Unified.Local19.DoubleRolle
import Unified.Local19.Remainder

/-! The Hermite pointwise remainder before integration, for the
19 interior nodes in gauss-hermite-remainder-proof, 25b7dffd. -/

noncomputable section
open Finset Polynomial
open Set (Icc Ioo)

namespace Unified.Local19

private theorem polynomial_analytic (P : ℝ[X]) (x : ℝ) :
    AnalyticAt ℝ (fun y => P.eval y) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using! hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact analyticAt_const.mul (analyticAt_id.pow n)

theorem hermite_remainder {l h b A : ℝ} {f : ℝ → ℝ} {u : Fin 19 → ℝ}
    (hu : Function.Injective u) (hI : ∀ i, u i ∈ Ioo l h)
    (hb : 0 < b) (ha : 0 ≤ A) (hf : DiscBound (Icc l h) f b A)
    {P : ℝ[X]} (hdeg : P.natDegree < 38) (hp : ∀ i, P.eval (u i) = f (u i))
    (hp' : ∀ i, P.derivative.eval (u i) = deriv f (u i))
    {x : ℝ} (hx : x ∈ Icc l h) :
    |f x - P.eval x| ≤ A / b ^ 38 * ((Lagrange.nodal univ u).eval x)^2 := by
  let d := univ.image u
  have hc : d.card = 19 := by
    unfold d
    rw [card_image_of_injective _ hu, card_univ, Fintype.card_fin]
  have hmem (y) (hy : y ∈ d) : y ∈ Ioo l h := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact hI i
  by_cases hnode : x ∈ d
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hnode
    rw [hp, sub_self, abs_zero]
    positivity
  let Q := (Lagrange.nodal univ u)^2
  have hqm : Q.Monic := Lagrange.nodal_monic.pow _
  have hqd : Q.natDegree = 38 := by
    unfold Q
    rw [Lagrange.nodal_monic.natDegree_pow, Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  have hq (i) : Q.eval (u i) = 0 := by
    unfold Q
    rw [eval_pow, Lagrange.eval_nodal_at_node (mem_univ i)]
    norm_num
  have hq' (i) : Q.derivative.eval (u i) = 0 := by
    unfold Q
    rw [sq, derivative_mul, eval_add, eval_mul, eval_mul, Lagrange.eval_nodal_at_node (mem_univ i)]
    ring
  have hqx : Q.eval x ≠ 0 := by
    unfold Q
    rw [eval_pow]
    exact pow_ne_zero _ (Lagrange.eval_nodal_not_at_node fun j hj h =>
      hnode (mem_image.mpr ⟨j, hj, h.symm⟩))
  let c := (f x - P.eval x) / Q.eval x
  let g := fun y => f y - P.eval y - c * Q.eval y
  have hcx : c * Q.eval x = f x - P.eval x := div_mul_cancel₀ _ hqx
  have hd (y) (hy : y ∈ Ioo l h) := hf.analyticAt hb (Icc_mem_nhds hy.1 hy.2)
  have hcg : ContinuousOn g (Icc l h) :=
    ((hf.continuousOn hb).sub P.continuousOn).sub (continuousOn_const.mul Q.continuousOn)
  have hdg (y) (hy : y ∈ Ioo l h) : AnalyticAt ℝ g y :=
    ((hd y hy).sub (polynomial_analytic P y)).sub (analyticAt_const.mul (polynomial_analytic Q y))
  have hz (y) (hy : y ∈ insert x d) : g y = 0 := by
    rcases mem_insert.mp hy with rfl | h
    · exact sub_eq_zero.mpr hcx.symm
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    simp only [g, hp, hq, sub_self, mul_zero]
  have hz' (y) (hy : y ∈ d) : deriv g y = 0 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    have dh := (((hd _ (hI i)).differentiableAt.hasDerivAt.sub (P.hasDerivAt (u i))).sub
      ((Q.hasDerivAt (u i)).const_mul c)).deriv
    simpa only [hp', hq', sub_self, mul_zero] using! dh
  have hm (y) (hy : y ∈ insert x d) : y ∈ Icc l h := by
    rcases mem_insert.mp hy with rfl | h
    · exact hx
    · exact Set.Ioo_subset_Icc_self (hmem y h)
  obtain ⟨ξ,hξ,he⟩ := double_rolle hcg hdg (insert x d) d
    (by rw [card_insert_of_notMem hnode, hc]) hc (subset_insert _ _) hm hmem hz hz'
  have hpder : iteratedDeriv 38 (fun y => P.eval y) ξ = 0 := by
    rw [iteratedDeriv_eval, iterate_derivative_eq_zero hdeg, eval_zero]
  have hfd : ContDiffAt ℝ (38 : ℕ) (fun y => f y - P.eval y) ξ :=
    ((hd ξ hξ).sub (polynomial_analytic P ξ)).contDiffAt
  have hqdiff : ContDiffAt ℝ (38 : ℕ) (fun y => c * Q.eval y) ξ :=
    ((analyticAt_const (v := c)).mul (polynomial_analytic Q ξ)).contDiffAt
  dsimp only [g] at he
  rw [iteratedDeriv_fun_sub hfd hqdiff,
    iteratedDeriv_fun_sub (hd ξ hξ).contDiffAt (polynomial_analytic P ξ).contDiffAt,
    hpder, sub_zero, iteratedDeriv_const_mul_field, iteratedDeriv_monic hqm hqd] at he
  have hfac : (0 : ℝ) < Nat.factorial 38 := by positivity
  have hbound : |c| ≤ A / b ^ 38 := by
    have he' := (hf.interior_estimate hb (Icc_mem_nhds hξ.1 hξ.2) 38).2
    rw [sub_eq_zero.mp he, abs_mul, abs_of_pos hfac] at he'
    exact le_of_mul_le_mul_right (he'.trans_eq (by ring)) hfac
  rw [← hcx, abs_mul]
  unfold Q
  rw [eval_pow, abs_of_nonneg (sq_nonneg ((Lagrange.nodal univ u).eval x))]
  exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)

end Unified.Local19
