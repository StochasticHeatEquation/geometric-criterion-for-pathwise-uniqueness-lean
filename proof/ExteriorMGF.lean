import Mathlib
open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal
noncomputable section
namespace Exterior
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

theorem abs_mgf {X : Ω → ℝ} {v : ℝ≥0} (hl : HasLaw X (gaussianReal 0 v) P)
    {r l : ℝ} (hr : 0 < r) (hv : (v:ℝ) ≤ r^2) (hp : 0 ≤ l) :
    0 < mgf (fun z => |X z| / r) P l ∧
    mgf (fun z => |X z| / r) P l ≤ exp (1 + l^2/2) := by
  let k := l/r
  have hi (b : ℝ) : Integrable (fun z => exp (b * X z)) P :=
    hl.integrable_comp (integrable_exp_mul_gaussianReal b)
  have eq (b : ℝ) : (∫ z, exp (b * X z) ∂P) = exp (v*b^2/2) := by
    have h := hl.integral_comp (integrable_exp_mul_gaussianReal b).aestronglyMeasurable
    refine h.trans ?_
    change mgf id (gaussianReal 0 v) b = _
    rw [mgf_id_gaussianReal]
    simp
  have bound (z : Ω) : exp (l * (|X z| / r)) ≤ exp (k * X z) + exp (-k * X z) := by
    have hk : 0 ≤ k := div_nonneg hp hr.le
    simpa only [abs_mul,abs_div,abs_of_nonneg hp,abs_of_nonneg hr.le,neg_mul,k,div_mul_eq_mul_div,mul_div_assoc]
      using Real.exp_abs_le (k * X z)
  have hmeas := ((hl.aemeasurable.abs.div_const r).const_mul l).exp
  have hi' := ((hi k).add (hi (-k))).mono_nonneg hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le) (Filter.Eventually.of_forall bound)
  refine ⟨mgf_pos hi',?_⟩
  unfold mgf
  refine (integral_mono hi' ((hi k).add (hi (-k))) bound).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi k) (hi (-k)),eq,eq,neg_sq,← two_mul,exp_add]
  have h : (v:ℝ) * k^2 ≤ l^2 := by
    unfold k
    rw [div_pow, ← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg l)]
  exact mul_le_mul (by linarith [Real.add_one_le_exp 1]) (exp_le_exp.mpr (by linarith))
    (exp_pos _).le (exp_pos _).le

#print axioms abs_mgf
end Exterior
