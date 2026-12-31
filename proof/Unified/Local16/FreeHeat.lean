import Unified.Local16.ZoomTail

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {T : ℝ≥0} {k γ q C b t R M : ℝ}
  {f g : ℝ → ℝ}

def freePeak (t : ℝ) := (Real.sqrt (2 * Real.pi * t))⁻¹

def freeHigh (R : ℝ) := freePeak (1/2) * Real.exp (R^2) / freePeak 64

theorem freeHigh_pos (R : ℝ) : 0 < freeHigh R := by unfold freeHigh freePeak; positivity

theorem free_upper (ht : t ∈ Icc (1/2:ℝ) 33) {x : ℝ} (hx : |x| ≤ R) (y : ℝ) :
    heatKernel t (x-y) ≤ freeHigh R * heatKernel 64 y := by
  have hp : 0 < t := by linarith [ht.1]
  have h : freePeak t ≤ freePeak (1/2) := by
    unfold freePeak
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left ht.1 (by positivity)))
  have hr : x^2 ≤ R^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have he : -((x-y)^2)/(2*t) ≤ R^2 + -(y^2)/(2*64) := by
    refine le_trans (b := -((x-y)^2)/66) ?_ ?_
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg (sq_nonneg (x-y)) (sub_nonneg.mpr ht.2)]
    nlinarith [sq_nonneg (31*y-64*x),sq_nonneg x]
  rw [heatKernel,ite_eq_left hp,heatKernel,ite_eq_left (by norm_num : (0:ℝ) < 64)]
  refine (mul_le_mul h (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
    (by unfold freePeak; positivity)).trans_eq ?_
  change freePeak _ * _ = freeHigh R * (freePeak 64 * _)
  rw [Real.exp_add]
  have ha : 0 < freePeak 64 := by unfold freePeak; positivity
  unfold freeHigh
  field_simp

theorem free_lower (ht : t ∈ Icc (1/2:ℝ) 1) {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    freePeak 1 * Real.exp (-(2*R)^2) ≤ heatKernel t (x-y) := by
  have hp : 0 < t := by linarith [ht.1]
  have h : freePeak 1 ≤ freePeak t := by
    unfold freePeak
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
  have hd : |x-y| ≤ 2*R := by linarith [abs_sub x y]
  have hr : (x-y)^2 ≤ (2*R)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [heatKernel,ite_eq_left hp]
  apply mul_le_mul h _ (Real.exp_pos _).le (by unfold freePeak; positivity)
  rw [Real.exp_le_exp,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (2*R)) (sub_nonneg.mpr ht.1)]

theorem free_compare (hf : IsTest f) (hg : IsTest g) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t ∈ Icc (1/2:ℝ) 1, ∀ x ∈ tsupport f, ∀ y,
      a * g y ≤ heatKernel t (x-y) ∧ heatKernel t (x-y) ≤ b * heatKernel 64 y := by
  obtain ⟨R,hR⟩ := ((show IsCompact (tsupport f) from hf.2).union hg.2).isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := hg.2.exists_bound_of_continuous hg.1.continuous
  let a := freePeak 1 * Real.exp (-(2*R)^2)
  have ha : 0 < a := by unfold a freePeak; positivity
  have hb : 0 < max B 1 := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨a/max B 1,freeHigh R,div_pos ha hb,freeHigh_pos R,fun t ht x hx y => ⟨?_,
    free_upper ⟨ht.1,by linarith [ht.2]⟩ (hR x (.inl hx)) y⟩⟩
  by_cases hy : g y = 0
  · rw [hy,mul_zero]; exact heatKernel_nonneg _ _
  have hs : y ∈ tsupport g := subset_closure (show y ∈ Function.support g from hy)
  refine le_trans ?_ (free_lower ht (hR x (.inl hx)) (hR y (.inr hs)))
  have h : g y ≤ max B 1 := (le_abs_self _).trans ((hB y).trans (le_max_left ..))
  exact (mul_le_mul_of_nonneg_left h (div_pos ha hb).le).trans_eq (div_mul_cancel₀ a hb.ne')

theorem free_mass_heat (ht : t ∈ Icc (1/2:ℝ) 1) (μ : FiniteMeasure ℝ) :
    (∫ x, heatKernel 32 x * HeatStart.evolve μ t x) ≤ freeHigh 0 * pair μ (heatKernel 64) := by
  have he := HeatStart.semigroup μ (by norm_num : (0:ℝ)<32) (by linarith [ht.1] : 0 < t) 0
  simp only [zero_sub,heatKernel_neg] at he
  rw [he,HeatStart.evolve,pair,← integral_const_mul]
  have hi : Integrable (heatKernel 64) μ.toMeasure := by
    simpa only [zero_sub,heatKernel_neg] using HeatStart.slice_integrable μ (by norm_num : (0:ℝ)<64) 0
  exact integral_mono (HeatStart.slice_integrable μ (by linarith [ht.1]) 0)
    (hi.const_mul _) (free_upper ⟨by linarith [ht.1],by linarith [ht.2]⟩ (by simp : |(0:ℝ)| ≤ 0))

end Unified.Local16.Control
