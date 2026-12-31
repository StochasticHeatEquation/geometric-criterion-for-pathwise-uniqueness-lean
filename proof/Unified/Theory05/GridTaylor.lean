import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Unified.Theory05.GridMesh

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

theorem first {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (x y : ℝ) :
    ∃ u ∈ Icc (0:ℝ) 1, f y - f x = f' (x + u * (y-x)) * (y-x) := by
  let g (u : ℝ) := f (x + u * (y-x))
  have hd (u) : HasDerivAt g (f' (x + u * (y-x)) * (y-x)) u := by
    simpa [g,Function.comp_def] using! (h _).comp u
      (((hasDerivAt_id' u).mul_const (y-x)).const_add x)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one
    (continuous_iff_continuousAt.mpr (fun v => (hd v).continuousAt)).continuousOn (fun v _ => hd v)
  exact ⟨u,Ioo_subset_Icc_self hu,by simpa [g] using he.symm⟩

theorem second {f f' f'' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x)
    (h' : ∀ x, HasDerivAt f' (f'' x) x) (x y : ℝ) :
    ∃ u ∈ Icc (0:ℝ) 1, f y - f x = f' x * (y-x) + f'' (x + u * (y-x)) / 2 * (y-x)^2 := by
  let d := y-x
  let g (u : ℝ) := f (x + u * d) - u * (f' x * d)
  have hd (u) : HasDerivAt g (f' (x + u * d)*d - f' x*d) u := by
    simpa [g,Function.comp_def] using! ((h _).comp u
      (((hasDerivAt_id' u).mul_const d).const_add x)).sub
        ((hasDerivAt_id' u).mul_const (f' x*d))
  have hp (u : ℝ) : HasDerivAt (fun v => v^2) (2*u) u := by
    simpa using! (hasDerivAt_id' u).pow 2
  obtain ⟨u,hu,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g _ zero_lt_one
    (continuous_iff_continuousAt.mpr (fun v => (hd v).continuousAt)).continuousOn
    (fun v _ => hd v) (fun v => v^2) (fun v => 2*v) (by fun_prop) (fun v _ => hp v)
  obtain ⟨v,hv,hv'⟩ := first h' x (x+u*d)
  refine ⟨v*u,⟨mul_nonneg hv.1 hu.1.le,(mul_le_of_le_one_left hu.1.le hv.2).trans hu.2.le⟩,?_⟩
  have hy : x+d = y := by unfold d; ring
  simp only [one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,one_mul,zero_mul,g,hy,add_zero] at he
  rw [add_sub_cancel_left,← mul_assoc v u d] at hv'
  change f y - f x = f' x * d + f'' (x + v*u*d) / 2 * d^2
  apply mul_left_cancel₀ hu.1.ne'
  linear_combination -he / 2 + d * hv' / 2

#print axioms second
end Theory05.Walsh.Grid
