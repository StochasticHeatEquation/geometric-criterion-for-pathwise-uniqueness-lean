import Unified.Theory08.Update
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Unified.Theory08

/-- In physical coordinates take a(y)=h⁻ᵏpₕ(x-y), T(y)=√(c/h)(y-x). -/
def normalized (a T : ℝ → ℝ) (m : Measure ℝ) :=
  ENNReal.ofReal (1 / ∫ y, a y ∂m) • (m.withDensity (fun y => ENNReal.ofReal (a y))).map T

variable {a T : ℝ → ℝ} {m : Measure ℝ} {w : ℝ}

theorem normalized_probability (ha : ∀ y, 0 ≤ a y) (ht : Measurable T)
    (hz : 0 < ∫ y, a y ∂m) : IsProbabilityMeasure (normalized a T m) := by
  have hi : Integrable a m := by
    by_contra hh
    exact hz.ne' (integral_undef hh)
  constructor
  rw [normalized, smul_apply, Measure.map_apply ht MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ ha), smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hz.ne', ENNReal.ofReal_one]

theorem new_mass (hz : 0 < ∫ y, a y ∂m) (hw : 0 ≤ w) (y : ℝ) :
    (∫ r, a r ∂(m + ENNReal.ofReal w • Measure.dirac y)) =
    (∫ r, a r ∂m) * (1 + a y / (∫ r, a r ∂m) * w) := by
  have hi : Integrable a m := by
    by_contra hh
    exact hz.ne' (integral_undef hh)
  have hd : Integrable a (Measure.dirac y) := integrable_dirac (by simp)
  rw [integral_add_measure hi (hd.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    ENNReal.toReal_ofReal hw, integral_dirac, smul_eq_mul]
  field_simp

theorem normalized_insert (ha : ∀ y, 0 ≤ a y) (ht : Measurable T)
    (hz : 0 < ∫ y, a y ∂m) (hw : 0 ≤ w) (y : ℝ) :
    normalized a T (m + ENNReal.ofReal w • Measure.dirac y) =
      update (normalized a T m) (T y) (a y / (∫ r, a r ∂m) * w) := by
  let z := ∫ r, a r ∂m
  let ξ := a y / z * w
  have hp : 0 < z := hz
  have hy := ha y
  have hξ : 0 ≤ ξ := by unfold ξ; positivity
  have h1 : 1 / (z*(1+ξ)) = 1 / (1+ξ) * (1/z) := by simp only [one_div, mul_inv_rev]
  have h2 : 1 / (z*(1+ξ)) * (w*a y) = 1 / (1+ξ) * ξ := by
    rw [h1]
    unfold ξ
    ring
  unfold normalized update
  rw [new_mass hz hw, withDensity_add_measure, withDensity_smul_measure,
    dirac_withDensity, Measure.map_add _ _ ht, Measure.map_smul _ ht.aemeasurable,
    Measure.map_smul _ ht.aemeasurable, Measure.map_dirac, smul_smul (ENNReal.ofReal w),
    ← ENNReal.ofReal_mul hw, smul_add, smul_add]
  simp only [smul_smul]
  have c1 : ENNReal.ofReal (1/(z*(1+ξ))) =
      ENNReal.ofReal (1/(1+ξ)) * ENNReal.ofReal (1/z) := by
    rw [← ENNReal.ofReal_mul (by positivity), h1]
  have c2 : ENNReal.ofReal (1/(z*(1+ξ))) * ENNReal.ofReal (w*a y) =
      ENNReal.ofReal (1/(1+ξ)) * ENNReal.ofReal ξ := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), h2]
  exact congrArg₂ (· + ·) (congrArg (fun k : ℝ≥0∞ => k •
    (m.withDensity fun s => ENNReal.ofReal (a s)).map T) c1)
    (congrArg (fun k : ℝ≥0∞ => k • Measure.dirac (T y)) c2)

end Unified.Theory08
