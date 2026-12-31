import Unified.Local18.Barrier
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Integrated Hölder step, including j = 1 and zero weight.
The envisaged weight on the pre-crossing region is H / |G| times
the space-time-probability measure. With f = |G| v / H the j-th
integral is controlled by the weighted clock estimate. -/
noncomputable section
open MeasureTheory Set

namespace Unified.Local18

theorem clock_holder {S : Type*} [MeasurableSpace S] {W : Measure S} [IsFiniteMeasure W]
    {f : S → ℝ} {j : ℝ} (hj : 1 ≤ j) (hf : ∀ᵐ z ∂W, 0 ≤ f z)
    (hi : Integrable f W) (hi' : Integrable (fun z => f z ^ j) W) :
    (∫ z, f z ∂W) ^ j ≤ (∫ z, f z ^ j ∂W) * W.real univ ^ (j-1) := by
  have jp := zero_lt_one.trans_le hj
  rcases eq_or_ne W 0 with hz | hz
  · simp [hz, Real.zero_rpow jp.ne']
  have : NeZero W := ⟨hz⟩
  have hm : 0 < W.real univ := measureReal_univ_pos
  have he := (convexOn_rpow hj).map_average_le (Real.continuous_rpow_const jp.le).continuousOn
    isClosed_Ici (f := f) hf hi hi'
  have h := measure_smul_average W f
  rw [smul_eq_mul] at h
  have ha : 0 ≤ ⨍ z, f z ∂W := by
    rw [average_eq, smul_eq_mul]
    exact mul_nonneg (by positivity) (integral_nonneg_of_ae hf)
  rw [← h, Real.mul_rpow hm.le ha]
  refine (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hm.le j)).trans_eq ?_
  rw [average_eq, smul_eq_mul, Real.rpow_sub hm, Real.rpow_one, div_eq_mul_inv]
  ring

theorem clock_near {S : Type*} [MeasurableSpace S] {W : Measure S} [IsFiniteMeasure W]
    {f : S → ℝ} {j d C m : ℝ} {n : ℕ} (hj : 1 ≤ j)
    (hf : ∀ᵐ z ∂W, 0 ≤ f z) (hi : Integrable f W) (hi' : Integrable (fun z => f z ^ j) W)
    (clock : (∫ z, f z ^ j ∂W) ≤ C * barrier d j C n ^ d * m)
    (mass : W.real univ ≤ stepTime n * m) :
    (∫ z, f z ∂W) ^ j ≤ C * barrier d j C n ^ d * m * (stepTime n * m) ^ (j-1) := by
  have a := integral_nonneg_of_ae (hf.mono fun z h => Real.rpow_nonneg h j)
  exact (clock_holder hj hf hi hi').trans (mul_le_mul clock
    (Real.rpow_le_rpow measureReal_nonneg mass (sub_nonneg.mpr hj))
    (Real.rpow_nonneg measureReal_nonneg _) (a.trans clock))

end Unified.Local18
