import Unified.Laplace30.CoarseStop

/-! The first-visit increment. Normalize arbitrary supported finite
increments only in the positive-mass branch. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

theorem normalized_increment {ν : State} (hs : ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0)
    (hz : 0 < mass ν) :
    ∃ π₀ : State, IsProbabilityMeasure π₀.toMeasure ∧
      Integrable (fun y : ℝ => y^2) π₀.toMeasure ∧
      (∫ y, y^2 ∂π₀.toMeasure) ≤ 1 ∧ (mass ν).toNNReal • π₀ = ν := by
  let z := (mass ν).toNNReal
  let π₀ := z⁻¹ • ν
  have hz' : z ≠ 0 := (Real.toNNReal_pos.mpr hz).ne'
  have hp : IsProbabilityMeasure π₀.toMeasure := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    change π₀.toMeasure.real univ = _
    rw [show π₀ = z⁻¹ • ν from rfl, FiniteMeasure.toMeasure_smul,
      measureReal_nnreal_smul_apply,NNReal.coe_inv,ENNReal.toReal_one]
    change (↑z : ℝ)⁻¹ * mass ν = 1
    rw [show (↑z : ℝ) = mass ν from Real.coe_toNNReal _ hz.le,inv_mul_cancel₀ hz.ne']
  have hm : ∀ᵐ y ∂π₀.toMeasure, y ∈ Icc (-1:ℝ) 1 := by
    rw [ae_iff]
    change π₀.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0
    rw [show π₀ = z⁻¹ • ν from rfl, FiniteMeasure.toMeasure_smul,
      Measure.smul_apply,hs,smul_zero]
  have hle : ∀ᵐ y ∂π₀.toMeasure, y^2 ≤ 1 := by
    filter_upwards [hm] with y hy
    nlinarith [hy.1,hy.2]
  have hi : Integrable (fun y : ℝ => y^2) π₀.toMeasure := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hle] with y hy
    simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y)] using hy
  refine ⟨π₀,hp,hi,?_,smul_inv_smul₀ hz' ν⟩
  letI := hp
  simpa using integral_mono_ae hi (integrable_const (1:ℝ)) hle

theorem heat_test {H : ℝ} (hH : 0 < H) :
    Test (heatKernel H) (Real.sqrt (2*Real.pi*H))⁻¹ := by
  refine ⟨(continuous_heatKernel hH).measurable,fun _ => (heatKernel_pos hH _).le,?_⟩
  intro x
  rw [heatKernel, if_pos hH]
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

theorem heat_shift {H : ℝ} (hH : 0 < H) (x : ℝ) :
    smooth 1 (heatKernel H) x = heatKernel (1+H) x := by
  rw [smooth_original]
  have e := integral_heatKernel_mul_heatKernel zero_lt_one hH x 0
  simp_rw [sub_zero] at e
  rw [← e]
  apply integral_congr_ae
  filter_upwards with y
  rw [←heatKernel_neg 1 (y-x),neg_sub]

theorem heat_control {H : ℝ} (hH : 0 < H) (x : ℝ) :
    heatKernel (1+H) x ≤ 2*heatKernel (2*H+4) x := by
  let a := 1+H
  let b := 2*H+4
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a ≤ b := by unfold a b; linarith
  have hba : b ≤ 4*a := by unfold a b; linarith
  have hdiv : -x^2/(2*a) ≤ -x^2/(2*b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hab)]
  have hs : √(2*π*b) ≤ 2*√(2*π*a) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*π*b by positivity),
      Real.sq_sqrt (show 0 ≤ 2*π*a by positivity),
      mul_le_mul_of_nonneg_left hba (show 0 ≤ 2*π by positivity),
      Real.sqrt_nonneg (2*π*a)]
  have hr : (√(2*π*a))⁻¹ ≤ 2*(√(2*π*b))⁻¹ := by
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hs
  change heatKernel a x ≤ 2 * heatKernel b x
  rw [heatKernel,if_pos ha,heatKernel,if_pos hb,←mul_assoc]
  exact mul_le_mul hr (exp_le_exp.mpr hdiv) (exp_pos _).le (by positivity)

end Unified.Laplace30.Coarse
