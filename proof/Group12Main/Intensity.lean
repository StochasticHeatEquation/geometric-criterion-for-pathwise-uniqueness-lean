import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace SHEUnified.Group12.Increment

def intensity (j : ℝ) (u v : ℝ≥0) : ℝ≥0∞ :=
  ((u : ℝ≥0∞) + v)^j - (u : ℝ≥0∞)^j

lemma intensity_lower {j : ℝ} (hj : 1 ≤ j) (u v : ℝ≥0) :
    (v : ℝ≥0∞)^j ≤ intensity j u v := by
  have hu : (u : ℝ≥0∞)^j ≠ ∞ := by
    rw [← ENNReal.coe_rpow_of_nonneg _ (zero_le_one.trans hj)]
    exact ENNReal.coe_ne_top
  exact ENNReal.le_sub_of_add_le_left hu (ENNReal.add_rpow_le_rpow_add _ _ hj)

/-- The Laplace drift must use the actual increment intensity. The
    lower clock in the near-region estimate only needs v^j. -/
lemma integral_lower {j : ℝ} (hj : 1 ≤ j) (T : ℝ)
    (A : ℝ → ℝ≥0∞) (B : ℝ → ℝ → ℝ≥0∞) (u v : ℝ → ℝ → ℝ≥0) :
    (∫⁻ s in Ioc 0 T, A s * ∫⁻ y : ℝ, B s y * (v s y : ℝ≥0∞)^j) ≤
      ∫⁻ s in Ioc 0 T, A s * ∫⁻ y : ℝ, B s y * intensity j (u s y) (v s y) :=
  lintegral_mono fun _s => mul_le_mul_right
    (lintegral_mono fun _y => mul_le_mul_right (intensity_lower hj _ _) _) _

end SHEUnified.Group12.Increment
end

#check SHEUnified.Group12.Increment.intensity_lower
#print axioms SHEUnified.Group12.Increment.intensity_lower
#check SHEUnified.Group12.Increment.integral_lower
#print axioms SHEUnified.Group12.Increment.integral_lower
