import Unified.Local19.Nodes
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! A second proof of the square bound in gauss-hermite-remainder.
The monic degree-38 Chebyshev polynomial has nonpositive integral.
Subtracting it from the squared monic nodal polynomial leaves degree ≤37,
so positivity and exactness suffice. No Legendre norm is needed. -/

noncomputable section
open Finset Real Polynomial MeasureTheory

namespace Unified.Local19

private theorem signed_moment : (∫ t in (0 : ℝ)..π, cos (38*t) * sin t) ≤ 0 := by
  let F := fun t : ℝ => cos (37*t)/74 - cos (39*t)/78
  have hd (t : ℝ) : HasDerivAt F (cos (38*t) * sin t) t := by
    have he := sin_sub_sin (39*t) (37*t)
    rw [show (39*t-37*t)/2 = t by ring, show (39*t+37*t)/2 = 38*t by ring] at he
    have h := ((((hasDerivAt_id' t).const_mul 37).cos).div_const 74).sub
      ((((hasDerivAt_id' t).const_mul 39).cos).div_const 78)
    convert h using 1
    linarith
  have h37 : cos (37*π) = -1 := by convert cos_nat_mul_pi 37 using 1; norm_num
  have h39 : cos (39*π) = -1 := by convert cos_nat_mul_pi 39 using 1; norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [F, h37, h39]

theorem nodal_integral_nonpos {a h : ℝ} (hh : 0 < h) :
    (∫ x in Set.Ioc a (a+h), (nodal a (a+h) 38).eval x) ≤ 0 := by
  let f := fun t : ℝ => a + h * (1 - cos t) / 2
  let g := fun t : ℝ => h * sin t / 2
  let P := nodal a (a+h) 38
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hd' := ((((hasDerivAt_cos t).const_sub 1).const_mul h).div_const 2).const_add a
    simpa only [neg_neg] using hd'
  have h0 : f 0 = a := by simp [f]
  have hπ : f π = a+h := by simp [f]; ring
  have hc (t : ℝ) : (coordinate a (a+h)).eval (f t) = cos t := by
    simp only [coordinate, f, eval_add, eval_mul, eval_C, eval_X, add_sub_cancel_left]
    field_simp
    ring
  have he (t : ℝ) :
      ((fun x => P.eval x) ∘ f) t * g t =
      ((h / 4) ^ 38 * h) * (cos (38*t) * sin t) := by
    simp only [Function.comp_apply, P, nodal, eval_mul, eval_C, eval_comp, hc, firstKind_cos,
      add_sub_cancel_left, g]
    norm_num
    ring
  have hsubst := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (fun t _ => hd t) (show ContinuousOn g _ by unfold g; fun_prop) P.continuous
  rw [h0, hπ, intervalIntegral.integral_of_le (show a ≤ a+h by linarith)] at hsubst
  simp_rw [he] at hsubst
  rw [intervalIntegral.integral_const_mul] at hsubst
  exact hsubst.symm.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) signed_moment)

theorem square_from_moments {a h : ℝ} {u : Fin 19 → ℝ} {w : Fin 19 → ℝ}
    (hh : 0 < h) (hi : ∀ i, u i ∈ Set.Icc a (a+h)) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ P : ℝ[X], P.natDegree < 38 →
      (∫ s in Set.Ioc a (a+h), P.eval s) = ∑ i, w i * P.eval (u i)) :
    (∫ s in Set.Ioc a (a+h), ((Lagrange.nodal univ u).eval s)^2) ≤ 2*h*(h/4)^38 := by
  let P := nodal a (a+h) 38
  let Q := Lagrange.nodal univ u
  have hl : a < a+h := by linarith
  obtain ⟨hd,hm⟩ := nodal_degree_monic hl (show 0 < 38 by decide)
  have hp : P.IsMonicOfDegree 38 := ⟨hd, hm⟩
  have hq : (Q^2).IsMonicOfDegree 38 := by
    refine ⟨?_, Lagrange.nodal_monic.pow _⟩
    unfold Q
    rw [Lagrange.nodal_monic.natDegree_pow, Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  have eq := he (Q^2 - P) (hq.natDegree_sub_lt (by decide) hp)
  have hq0 (i) : Q.eval (u i) = 0 := Lagrange.eval_nodal_at_node (mem_univ i)
  have hQ : IntegrableOn (fun s => (Q.eval s)^2) (Set.Ioc a (a+h)) :=
    (Q.continuousOn.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hP : IntegrableOn (fun s => P.eval s) (Set.Ioc a (a+h)) :=
    P.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  simp only [eval_sub, eval_pow, hq0, show (0 : ℝ)^2 = 0 by norm_num, zero_sub] at eq
  rw [integral_sub hQ hP] at eq
  have hsum : ∑ i, w i = h := by
    have h1 := he 1 (by simp)
    simpa [Real.volume_real_Ioc_of_le hl.le] using h1.symm
  have hp0 : (∫ s in Set.Ioc a (a+h), P.eval s) ≤ 0 := nodal_integral_nonpos hh
  calc
    _ ≤ (∫ s in Set.Ioc a (a+h), (Q.eval s)^2) -
        (∫ s in Set.Ioc a (a+h), P.eval s) := by
          change (∫ s in Set.Ioc a (a+h), (Q.eval s)^2) ≤ _
          linarith
    _ = _ := eq
    _ ≤ ∑ i, w i * (2*(h/4)^38) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      have hbound := nodal_bound hl 38 (hi i)
      rw [add_sub_cancel_left] at hbound
      exact (neg_le_abs _).trans hbound
    _ = _ := by rw [← sum_mul, hsum]; ring

end Unified.Local19
