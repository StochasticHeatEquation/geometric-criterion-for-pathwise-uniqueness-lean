import Unified.HeatStart
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A supporting line for the heat kernel, combined at opposite spatial
points before integration. No moment of the initial measure is needed. -/
noncomputable section
open MeasureTheory Set SheTheorem
open scoped NNReal ENNReal
namespace Unified.TerminalInterval

abbrev State := FiniteMeasure ℝ

def gain : ℝ := Real.exp (-(1:ℝ) / 2)

theorem gain_pos : 0 < gain := Real.exp_pos _

private theorem support {h x y : ℝ} (hh : 0 < h) (hx : (x-y)^2 ≤ h) (z : ℝ) :
    gain * heatKernel h (y-z) * (1 + (x-y)*(z-y)/h) ≤ heatKernel h (x-z) := by
  let a := (x-y)*(z-y)/h
  have ha : 1 + a ≤ Real.exp a := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have he : -(1:ℝ)/2 + -((y-z)^2)/(2*h) + a ≤ -((x-z)^2)/(2*h) := by
    have e : -(1:ℝ)/2 + -((y-z)^2)/(2*h) + a =
        (-((x-z)^2) + ((x-y)^2-h))/(2*h) := by
      unfold a
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc
    _ ≤ gain * heatKernel h (y-z) * Real.exp a :=
      mul_le_mul_of_nonneg_left ha (mul_nonneg gain_pos.le (heatKernel_nonneg _ _))
    _ = (Real.sqrt (2*Real.pi*h))⁻¹ *
        Real.exp (-(1:ℝ)/2 + -((y-z)^2)/(2*h) + a) := by
          rw [gain, heatKernel, ite_eq_left hh, Real.exp_add, Real.exp_add]
          ring
    _ ≤ _ := by
      rw [heatKernel, ite_eq_left hh]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

private theorem bracket (μ : State) {h l y r : ℝ} (hh : 0 < h)
    (hl : l ∈ Ioo (y - Real.sqrt h) y) (hr : r ∈ Ioo y (y + Real.sqrt h)) :
    ((r-y)+(y-l)) * (gain * HeatStart.evolve μ h y) ≤
      (r-y) * HeatStart.evolve μ h l + (y-l) * HeatStart.evolve μ h r := by
  have a : 0 < r-y := sub_pos.mpr hr.1
  have b : 0 < y-l := sub_pos.mpr hl.2
  have el : (l-y)^2 ≤ h := by
    rw [sub_sq_comm]
    exact (sq_le_sq₀ b.le (Real.sqrt_nonneg h)).mpr (by linarith [hl.1]) |>.trans_eq
      (Real.sq_sqrt hh.le)
  have er : (r-y)^2 ≤ h := by
    exact (sq_le_sq₀ a.le (Real.sqrt_nonneg h)).mpr (by linarith [hr.2]) |>.trans_eq
      (Real.sq_sqrt hh.le)
  unfold HeatStart.evolve
  have i := HeatStart.slice_integrable μ hh
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((i l).const_mul _) ((i r).const_mul _)]
  refine integral_mono (((i y).const_mul _).const_mul _)
    (((i l).const_mul _).add ((i r).const_mul _)) ?_
  intro z
  have p := mul_le_mul_of_nonneg_left (support hh el z) a.le
  have q := mul_le_mul_of_nonneg_left (support hh er z) b.le
  change ((r-y)+(y-l)) * (gain * heatKernel h (y-z)) ≤
    (r-y) * heatKernel h (l-z) + (y-l) * heatKernel h (r-z)
  refine le_trans ?_ (add_le_add p q)
  exact le_of_eq (by ring)

theorem half_interval (μ : State) {h : ℝ} (hh : 0 < h) (y : ℝ) :
    ∃ I : Set ℝ, MeasurableSet I ∧ I ⊆ Metric.ball y (Real.sqrt h) ∧
      volume I ≠ ∞ ∧ volume.real I = Real.sqrt h ∧
      ∀ x ∈ I, gain * HeatStart.evolve μ h y ≤ HeatStart.evolve μ h x := by
  have hs := Real.sqrt_pos.mpr hh
  have sub (x : ℝ) (a : y - Real.sqrt h < x) (b : x < y + Real.sqrt h) :
      x ∈ Metric.ball y (Real.sqrt h) := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  by_cases hL : ∀ x ∈ Ioo (y - Real.sqrt h) y,
      gain * HeatStart.evolve μ h y ≤ HeatStart.evolve μ h x
  · refine ⟨Ioo (y - Real.sqrt h) y, measurableSet_Ioo, ?_,
      ((measure_mono Ioo_subset_Icc_self).trans_lt measure_Icc_lt_top).ne, ?_, hL⟩
    · exact fun x hx => sub x hx.1 (hx.2.trans (by linarith))
    · rw [Real.volume_real_Ioo_of_le (by linarith)]
      ring
  refine ⟨Ioo y (y + Real.sqrt h), measurableSet_Ioo, ?_,
    ((measure_mono Ioo_subset_Icc_self).trans_lt measure_Icc_lt_top).ne, ?_, ?_⟩
  · exact fun x hx => sub x ((show y - Real.sqrt h < y by linarith).trans hx.1) hx.2
  · rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  intro r hr
  by_contra hR
  apply hL
  intro l hl
  by_contra bad
  have p := mul_lt_mul_of_pos_left (lt_of_not_ge bad) (sub_pos.mpr hr.1)
  have q := mul_lt_mul_of_pos_left (lt_of_not_ge hR) (sub_pos.mpr hl.2)
  have H := bracket μ hh hl hr
  rw [add_mul] at H
  exact (not_lt_of_ge H) (add_lt_add p q)

end Unified.TerminalInterval
