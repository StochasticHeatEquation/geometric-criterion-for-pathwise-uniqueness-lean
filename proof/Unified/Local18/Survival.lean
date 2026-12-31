import Unified.Local18.Truncation
import Mathlib.Probability.Kernel.Defs

/-!
The unit-time consequence of 25b7dffd:components/interval-power-survival.tex.
Only four closed intervals of length one are used. Their open enlargements
have length 1+8R. Endpoints may be charged by the terminal measure.
-/
noncomputable section
open MeasureTheory Set ProbabilityTheory SheTheorem

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

theorem envelope_four {x M : ℝ} (hx : |x| ≤ M) (y : ℝ) :
    heatKernel 1 (y - x) ≤ (Real.sqrt 4 * Real.exp (M ^ 2 / 2)) * heatKernel 4 y := by
  have hn : Real.sqrt 4 * (Real.sqrt (2 * Real.pi * 4))⁻¹ =
      (Real.sqrt (2 * Real.pi * 1))⁻¹ := by
    rw [Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity) 4, mul_inv_rev,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one]
  have hxx := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hxx
  have he : -((y - x) ^ 2) / (2 * 1) ≤ M ^ 2 / 2 + -(y ^ 2) / (2 * 4) := by
    linarith only [sq_nonneg (y - 2*x), sq_nonneg y, hxx]
  rw [heatKernel, ite_eq_left zero_lt_one, heatKernel,
    ite_eq_left (show (0 : ℝ) < 4 by norm_num), mul_mul_mul_comm, hn, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

def intervalPrice (R : ℝ) : ℝ :=
  (1 + 8 * R) * (Real.sqrt 4 * Real.exp ((2 + 4 * R) ^ 2 / 2))

theorem interval_pairing (μ : FM) {a b R : ℝ} (hr : 0 ≤ R) (ha : -2 ≤ a)
    (hb : b ≤ 2) (hab : b - a = 1) :
    (∫ y, (∫ x in Ioo (a - 4 * R) (b + 4 * R), heatKernel 1 (y - x)) ∂(μ : Measure ℝ)) ≤
      intervalPrice R * moment μ 4 := by
  rw [moment, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ (fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _))
    ((kernel_integrable μ (by norm_num : (0 : ℝ) < 4)).const_mul _) ?_
  filter_upwards with y
  let c := (Real.sqrt 4 * Real.exp ((2 + 4 * R) ^ 2 / 2)) * heatKernel 4 y
  refine le_trans (b := ∫ _x in Ioo (a - 4 * R) (b + 4 * R), c) ?_ ?_
  · refine setIntegral_mono_on (integrable_heatKernel_sub zero_lt_one y).integrableOn
      (integrable_const c) measurableSet_Ioo ?_
    rintro x ⟨hl,hu⟩
    exact envelope_four (abs_le.mpr ⟨by linarith, by linarith⟩) y
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
    show b + 4 * R - (a - 4 * R) = 1 + 8 * R by linarith, intervalPrice, mul_assoc]

theorem split_mass (P : Measure FM) [IsProbabilityMeasure P] (a b c : ℝ) :
    P.real {η | 0 < (η : Measure ℝ) (Icc a c)} ≤
      P.real {η | 0 < (η : Measure ℝ) (Icc a b)} +
      P.real {η | 0 < (η : Measure ℝ) (Icc b c)} := by
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro η hη
  by_cases h : 0 < (η : Measure ℝ) (Icc a b)
  · exact Or.inl h
  right
  change 0 < (η : Measure ℝ) (Icc b c)
  change 0 < (η : Measure ℝ) (Icc a c) at hη
  apply pos_of_ne_zero
  intro he
  have hu := measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp h)) he
  exact (ne_of_gt hη) (measure_mono_null Icc_subset_Icc_union_Icc hu)

/-- Interval survival, specialized to unit length at horizon one. The
enlargement of [a,b] by (-4R,4R) is (a-4R,b+4R). -/
def unitIntervalSurvival (Q : Kernel FM FM) (C R : ℝ) : Prop :=
  ∀ μ : FM, ∀ a b : ℝ, b - a = 1 →
    (Q μ).real {η | 0 < (η : Measure ℝ) (Icc a b)} ≤
      C * ∫ y, (∫ x in Ioo (a - 4 * R) (b + 4 * R), heatKernel 1 (y - x)) ∂(μ : Measure ℝ)

theorem local_survival {Q : Kernel FM FM} [IsMarkovKernel Q] {C R : ℝ}
    (hc : 0 ≤ C) (hr : 0 < R) (h : unitIntervalSurvival Q C R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ μ, (Q μ).real {η | 0 < (η : Measure ℝ) (Icc (-2) 2)} ≤
      A * moment μ 4 := by
  refine ⟨4 * (C * intervalPrice R), by unfold intervalPrice; positivity, fun μ => ?_⟩
  have one (a b : ℝ) (ha : -2 ≤ a) (hb : b ≤ 2) (hab : b - a = 1) :
      (Q μ).real {η | 0 < (η : Measure ℝ) (Icc a b)} ≤ C * intervalPrice R * moment μ 4 := by
    rw [mul_assoc]
    exact (h μ a b hab).trans
      (mul_le_mul_of_nonneg_left (interval_pairing μ hr.le ha hb hab) hc)
  refine (split_mass (Q μ) (-2) 0 2).trans ?_
  refine (add_le_add (split_mass (Q μ) (-2) (-1) 0) (split_mass (Q μ) 0 1 2)).trans ?_
  refine (add_le_add (add_le_add (one _ _ ?_ ?_ ?_) (one _ _ ?_ ?_ ?_))
    (add_le_add (one _ _ ?_ ?_ ?_) (one _ _ ?_ ?_ ?_))).trans_eq ?_
  all_goals norm_num
  ring

end Unified.Local18
