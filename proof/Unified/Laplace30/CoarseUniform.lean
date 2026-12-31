import Unified.Laplace30.Coarse
import Unified.Laplace30.Short
import Unified.HeatStart
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Lower heat level and the uniform large increment used in the
coarse upper and difference estimates. No bound on η is used for the
pointwise heat estimate. The gap alone needs η ≤ |J|. -/

open MeasureTheory Filter Real Set SheTheorem
open scoped Topology NNReal
noncomputable section
namespace Unified.Laplace30.Coarse

def base (B : ℝ) := (Real.sqrt (4*Real.pi))⁻¹ * exp (-(4+2*(B+1)))

theorem base_pos (B : ℝ) : 0 < base B := by unfold base; positivity

theorem uniform_point {B v x : ℝ} (hB : 0 ≤ B) (hv : 1 ≤ v) (hv' : v ≤ 2)
    (hx : |x| ≤ 2) (y : ℝ) :
    base B ≤ heatKernel v (x-y) + (base B / (2*(B+1))) * y^2 := by
  have hv0 : 0 < v := by linarith
  have hc := base_pos B
  have hd : 0 < 2*(B+1) := by positivity
  rcases le_total (y^2) (2*(B+1)) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hxx : x^2 ≤ 4 := by nlinarith [sq_abs x,abs_nonneg x]
    have hs : (x-y)^2 ≤ 2*(4+2*(B+1)) := by nlinarith [sq_nonneg (x+y)]
    have hp : -(4+2*(B+1)) ≤ -((x-y)^2)/(2*v) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 4+2*(B+1) by positivity)]
    have ht : 2 * Real.pi * v ≤ 4 * Real.pi := by nlinarith [Real.pi_pos]
    rw [base,heatKernel,if_pos hv0]
    have hi := one_div_le_one_div_of_le (by positivity : 0 < Real.sqrt (2*Real.pi*v))
      (Real.sqrt_le_sqrt ht)
    rw [one_div,one_div] at hi
    exact mul_le_mul hi (exp_le_exp.mpr hp) (by positivity) (by positivity)
  · refine le_add_of_nonneg_of_le (heatKernel_nonneg _ _) ?_
    exact (div_mul_cancel₀ (base B) hd.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left h (by positivity))

theorem uniform_heat {B v x : ℝ} (hB : 0 ≤ B) (hv : 1 ≤ v) (hv' : v ≤ 2)
    (hx : |x| ≤ 2) (π₀ : State) (hp : IsProbabilityMeasure π₀.toMeasure)
    (hi : Integrable (fun y : ℝ => y^2) π₀.toMeasure)
    (hm : (∫ y, y^2 ∂π₀.toMeasure) ≤ B) :
    base B / 2 ≤ HeatStart.evolve π₀ v x := by
  letI := hp
  have hc := base_pos B
  have hu := HeatStart.slice_integrable π₀ (by linarith : 0 < v) x
  let q := base B / (2*(B+1))
  have hq : 0 ≤ q := by unfold q; positivity
  have hh := integral_mono (integrable_const (base B)) (hu.add (hi.const_mul q))
    (uniform_point hB hv hv' hx)
  simp only [Pi.add_apply] at hh
  rw [integral_add hu (hi.const_mul q),integral_const_mul,integral_const,
    probReal_univ,one_smul] at hh
  have bound : q * (B+1) = base B / 2 := by unfold q; field_simp
  have hsmall := mul_le_mul_of_nonneg_left (hm.trans (le_add_of_nonneg_right zero_le_one)) hq
  unfold HeatStart.evolve
  linarith

theorem uniform_threshold {γ L c C : ℝ} (hg : γ < 1)
    (hL : 0 < L) (hc : 0 < c) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ a η : ℝ, 0 < η → η ≤ a →
      C * exp (-(c*M^(1-γ))) + exp (-(c*M*a/η)) ≤ L/2 := by
  have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_iff_pos (tendsto_rpow_atTop (sub_pos.mpr hg))).mpr hc)
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_iff_pos (tendsto_id (α := ℝ))).mpr hc)
  have H := (h1.const_mul C).add h2
  rw [mul_zero,add_zero] at H
  obtain ⟨M,hM,hm⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (H.eventually (gt_mem_nhds (half_pos hL)))).exists
  refine ⟨M,hM,?_⟩
  intro a η hη ha
  have hpos : 0 < M := by linarith
  have ht : c*M ≤ c*M*a/η := (le_div_iff₀ hη).mpr
    (mul_le_mul_of_nonneg_left ha (by positivity))
  exact (add_le_add (le_refl _) (exp_le_exp.mpr (neg_le_neg ht))).trans hm.le

theorem difference_from_two_sides {γ L c C : ℝ} (hg : γ < 1)
    (hL : 0 < L) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ G : State → ℝ, StartConvex G → Decreases G →
      ∀ (μ π₀ : State) (a η z : ℝ), 0 < η → η ≤ a → z ∈ Icc (0:ℝ) 1 →
      L ≤ G μ →
      (∀ A : ℝ, 1 ≤ A → G (A.toNNReal • π₀) ≤
        C * exp (-(c*A^(1-γ))) + exp (-(c*A*a/η))) →
      b*z ≤ G μ - G (μ + z.toNNReal • π₀) := by
  obtain ⟨M,hM,ht⟩ := uniform_threshold (C := C) hg hL hc
  have hMp : 0 < M := by linarith
  refine ⟨L/(2*M),by positivity,?_⟩
  intro G hconv hdec μ π₀ a η z hη ha hz hl hu
  have hm : G (μ + M.toNNReal • π₀) ≤ G (M.toNNReal • π₀) := by
    apply hdec
    rw [add_comm, FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  exact increment_from_gap hconv μ π₀ hM hz hl (hm.trans ((hu M hM).trans (ht a η hη ha)))

end Unified.Laplace30.Coarse
