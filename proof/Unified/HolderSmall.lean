import Unified.HolderTrace

/-! Small slope at a higher moment. This keeps the heat evolution of
the initial measure separate from the constant part of the bound. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Regular
open HeatStart Shift Shift.Endpoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {D T : ℝ≥0} {a j q H γ t x y δ : ℝ} {A C : ℝ≥0∞} {L n : ℕ}

theorem small_slope {K : ℝ≥0∞} (hC : C < ∞) (hK : K < ∞) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d < ∞ ∧ d*C*K ≤ (2:ℝ≥0∞)⁻¹ := by
  let m := C*K*2 + 1
  have hm : m ≠ 0 := by unfold m; positivity
  have hm' : m ≠ ∞ := by unfold m; finiteness
  refine ⟨m⁻¹,ENNReal.inv_pos.mpr hm',lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hm),?_⟩
  rw [← one_div (2:ℝ≥0∞)]
  apply (ENNReal.le_div_iff_mul_le (by simp) (by simp)).mpr
  rw [mul_assoc, mul_assoc, ← mul_assoc C]
  exact (mul_le_mul_right (show C*K*2 ≤ m from le_self_add) _).trans
    (by rw [mul_comm]; exact ENNReal.mul_inv_le_one _)

theorem small_power (hj : 0 < j) (hq : j < q) {d : ℝ≥0∞} (hd : 0 < d) (hd' : d < ∞)
    (hA : A < ∞) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ x : ℝ≥0∞, A * x^j ≤ B + d*x^q := by
  let M := (A / d) ^ (q-j)⁻¹
  have hp := sub_pos.mpr hq
  have hm : M < ∞ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.div_ne_top hA.ne hd.ne')
  refine ⟨A*M^j,ENNReal.mul_lt_top hA (ENNReal.rpow_lt_top_of_nonneg hj.le hm.ne),fun x => ?_⟩
  rcases le_total x M with h|h
  · exact le_add_right (mul_le_mul_right (ENNReal.rpow_le_rpow h hj.le) _)
  have ha : A ≤ d * x^(q-j) := by
    have he := ENNReal.rpow_le_rpow h hp.le
    unfold M at he
    rw [ENNReal.rpow_inv_rpow hp.ne'] at he
    rw [mul_comm]
    exact (ENNReal.div_le_iff hd.ne' hd'.ne).mp he
  apply le_add_left
  exact (mul_le_mul_left ha _).trans_eq (by
    rw [mul_assoc,← ENNReal.rpow_add_of_nonneg _ _ hp.le hj.le,sub_add_cancel])

theorem power_triangle (hj : 1 ≤ j) (x y : ℝ) :
    ENNReal.ofReal |x| ^ j ≤ (2:ℝ≥0∞)^(j-1) * ENNReal.ofReal |y| ^ j +
      (2:ℝ≥0∞)^(j-1) * ENNReal.ofReal |x-y| ^ j := by
  have h : |x| ≤ |y| + |x-y| := by simpa using abs_add_le y (x-y)
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at he
  rw [← mul_add]
  exact (ENNReal.rpow_le_rpow he (zero_le_one.trans hj)).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hj)

theorem compare_power [IsProbabilityMeasure Q] {d B : ℝ≥0∞}
    (hj : 1 ≤ j) (hd : d < ∞)
    (hb : ∀ x : ℝ≥0∞, (2:ℝ≥0∞)^(j-1) * x^j ≤ B + d*x^q)
    {v w : Ω → ℝ} (hw : Measurable w) (E : Set Ω) :
    (∫⁻ ω in E, ENNReal.ofReal |v ω| ^ j ∂Q) ≤
      (2:ℝ≥0∞)^(j-1) * (∫⁻ ω, ENNReal.ofReal |w ω| ^ j ∂Q) +
      (B + d*(∫⁻ ω in E, ENNReal.ofReal |v ω - w ω| ^ q ∂Q)) := by
  have hm : Measurable (fun ω => ENNReal.ofReal |w ω| ^ j) :=
    (continuous_abs.measurable.comp hw).ennreal_ofReal.pow_const _
  refine (lintegral_mono (μ:=Q.restrict E) fun ω =>
    (power_triangle hj (v ω) (w ω)).trans (add_le_add le_rfl (hb _))).trans ?_
  have hm' : Measurable (fun ω => (2:ℝ≥0∞)^(j-1) * ENNReal.ofReal |w ω| ^ j) :=
    measurable_const.mul hm
  rw [lintegral_add_left hm',lintegral_const_mul _ hm,
    lintegral_add_left measurable_const,lintegral_const_mul' _ _ hd.ne,setLIntegral_const]
  exact add_le_add (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
    (add_le_add (mul_le_of_le_one_right' prob_le_one) le_rfl)

end Unified.Regular
