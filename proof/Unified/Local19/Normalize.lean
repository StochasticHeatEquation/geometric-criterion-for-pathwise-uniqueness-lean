import Unified.Local19.LegendreInput
import Unified.Local19.Square

/-! A single normalized degree-37 rule suffices. No panel-specific
moments, squared norm, analytic remainder or table error is assumed. -/

noncomputable section
open Finset Polynomial MeasureTheory

namespace Unified.Local19.Rule19

variable (g : Rule19)

structure Normalized : Prop where
  distinct : Function.Injective g.t
  interior : ∀ i, g.t i ∈ Set.Ioo (-1) 1
  exact37 : ∀ P : ℝ[X], P.natDegree < 38 →
    (∫ s in Set.Ioc (-1 : ℝ) 1, P.eval s) = ∑ i, g.w i * P.eval (g.t i)

variable {g}

theorem Normalized.affine (G : g.Normalized) (a h : ℝ) (hh : 0 < h)
    (P : ℝ[X]) (hp : P.natDegree < 38) :
    (∫ s in Set.Ioc a (a+h), P.eval s) = g.panel a h (fun s => P.eval s) := by
  let f := fun t : ℝ => a + h/2 * (1+t)
  let R : ℝ[X] := C a + C (h/2) * (1 + X)
  have hr : R.natDegree ≤ 1 := by
    unfold R
    refine (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans ?_))
    exact (natDegree_add_le _ _).trans (by simp)
  have he := G.exact37 (P.comp R) (by
    rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ hr).trans_lt (by simpa using hp))
  have hrt (t : ℝ) : (P.comp R).eval t = P.eval (f t) := by
    simp [R, f, eval_comp]
  simp_rw [hrt] at he
  have hd (t : ℝ) : HasDerivAt f (h/2) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_add 1).const_mul (h/2)).const_add a
  have hs := intervalIntegral.integral_comp_mul_deriv (a := -1) (b := 1)
    (f' := fun _ => h/2) (fun t _ => hd t) continuousOn_const P.continuous
  rw [show f (-1) = a by simp [f], show f 1 = a+h by unfold f; ring,
    intervalIntegral.integral_of_le (show a ≤ a+h by linarith),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    at hs
  simp only [Function.comp_apply] at hs
  rw [← hs, he, sum_mul]
  unfold panel
  exact sum_congr rfl fun i _ => by unfold weightAt nodeAt f; ring

theorem Normalized.polynomial (G : g.Normalized) : g.PolynomialRule where
  distinct := G.distinct
  interior := G.interior
  moments := G.affine
  square a h hh := square_from_moments (w := g.weightAt h) (u := g.nodeAt a h)
    hh (g.node_mem hh.le) (fun i => mul_nonneg (by positivity) (g.positive i).le)
    (G.affine a h hh)

theorem Normalized.gauss (G : g.Normalized) : g.GaussBound := G.polynomial.gauss

end Unified.Local19.Rule19
