import Unified.Local17.SmallDrift

/-! Strict pullback variance separates bounded narrow mass from a
large wide mass. We only need an arbitrary small coefficient, so a
two-region comparison replaces interpolation. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem heat_margin {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Ioc (0:ℝ) 64) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, heatKernel t x ≤ δ * heatKernel 128 x + C * heatKernel 1 x := by
  let A := (Real.sqrt (2*Real.pi*t))⁻¹
  let B := (Real.sqrt (2*Real.pi*128))⁻¹
  let D := (Real.sqrt (2*Real.pi*1))⁻¹
  have tp := ht.1
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hd : 0 < D := by unfold D; positivity
  let R := A/(δ*B)
  let C := A * Real.exp (128*R) / D
  refine ⟨C,by unfold C; positivity,fun x => ?_⟩
  rcases le_total R (x^2/256) with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by unfold C; positivity) (heatKernel_nonneg 1 _))
    have q : A/(δ*B) ≤ Real.exp (x^2/256) :=
      h.trans (by linarith [Real.add_one_le_exp (x^2/256)])
    have w : A * Real.exp (-(x^2/256)) ≤ δ*B := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (δ*B)]
      exact (div_le_iff₀ (by positivity)).mp q
    have e : -x^2/(2*t) ≤ -(x^2/256) + -x^2/(2*128) := by
      have z := div_le_div_of_nonneg_left (sq_nonneg x) (by positivity : 0 < 2*t)
        (by linarith [ht.2] : 2*t ≤ 128)
      rw [neg_div,neg_div]
      linarith
    rw [heatKernel,ite_eq_left tp,heatKernel,ite_eq_left (by norm_num : (0:ℝ)<128)]
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) ha.le).trans
    rw [Real.exp_add,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right w (Real.exp_pos _).le
  · refine le_add_of_nonneg_of_le (mul_nonneg hδ.le (heatKernel_nonneg 128 _)) ?_
    have e : -x^2/(2*t) ≤ 128*R + -x^2/(2*1) := by
      rw [neg_div]
      linarith [show 0 ≤ x^2/(2*t) by positivity]
    rw [heatKernel,ite_eq_left tp,heatKernel,ite_eq_left zero_lt_one]
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) ha.le).trans
    rw [Real.exp_add,← mul_assoc,← mul_assoc,show C * D = A * Real.exp (128*R)
      from div_mul_cancel₀ _ hd.ne']

theorem moment_margin {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Ioc (0:ℝ) 64) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : State, moment μ.val t ≤ δ * Y μ + C * Z μ := by
  obtain ⟨C,hc,h⟩ := heat_margin hδ ht
  refine ⟨C,hc,fun μ => ?_⟩
  unfold Y Z moment
  have i := (moment_int μ.val (by norm_num : (0:ℝ)<128)).const_mul δ
  have j := (moment_int μ.val zero_lt_one).const_mul C
  rw [← integral_const_mul,← integral_const_mul,← integral_add i j]
  exact integral_mono (moment_int μ.val ht.1) (i.add j) h

end Unified.Local17.Physical

#check Unified.Local17.Physical.heat_margin
#print axioms Unified.Local17.Physical.heat_margin
#check Unified.Local17.Physical.moment_margin
#print axioms Unified.Local17.Physical.moment_margin
