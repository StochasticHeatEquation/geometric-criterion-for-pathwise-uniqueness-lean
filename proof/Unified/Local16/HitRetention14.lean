import Unified.Local16.BiasedHitLowMass14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16

theorem standard_normal_half :
    (1/2 : ℝ≥0∞) ≤ gaussianReal 0 1 {z : ℝ | |z| < Real.sqrt 2} := by
  let S : Set ℝ := {z | Real.sqrt 2 ≤ |z|}
  have hm : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hM : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have h := meas_ge_le_variance_div_sq hM (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))
  simp only [id_eq,integral_id_gaussianReal,sub_zero,variance_id_gaussianReal,NNReal.coe_one,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  have hS : gaussianReal 0 1 S ≤ 1/2 := by
    simpa [S,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)] using h
  rw [show {z : ℝ | |z| < Real.sqrt 2} = Sᶜ by ext z; simp [S,not_le],
    measure_compl hm (measure_ne_top _ _),measure_univ]
  exact le_trans (by norm_num : (1/2 : ℝ≥0∞) ≤ 1-1/2) (tsub_le_tsub_left hS _)

/-- A true quantitative retention inequality at the original physical
sampling scales, including all centers and all durations up to 2u. -/
theorem heat_retention_half {u t R : ℝ} (hu : 0 < u) (ht : 0 ≤ t)
    (ht' : t ≤ 2*u) (hR : 8 ≤ R) (x y : ℝ) :
    (1/2 : ℝ≥0∞) * testOne (Metric.ball x (R*Real.sqrt u/2)) y ≤
      heatBorel t (testOne (Metric.ball x (3*R*Real.sqrt u/4))) y := by
  by_cases hy : y ∈ Metric.ball x (R*Real.sqrt u/2)
  · rw [testOne,indicator_of_mem hy,mul_one]
    have hy' : |y-x| < R*Real.sqrt u/2 := by simpa [Metric.mem_ball,Real.dist_eq] using hy
    let S : Set ℝ := {z | |z| < Real.sqrt 2}
    have hS : MeasurableSet S := measurableSet_lt continuous_abs.measurable measurable_const
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hr : Real.sqrt t ≤ Real.sqrt 2 * Real.sqrt u := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt ht'
    have hsmall (z : ℝ) (hz : z ∈ S) : Real.sqrt t*z+y ∈ Metric.ball x (3*R*Real.sqrt u/4) := by
      have hz' : |z| < Real.sqrt 2 := hz
      rw [Metric.mem_ball,Real.dist_eq]
      have h1 : Real.sqrt t * |z| ≤ 2 * Real.sqrt u := by
        refine (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans ?_
        calc
          Real.sqrt 2*Real.sqrt u*|z| ≤ Real.sqrt 2*Real.sqrt u*Real.sqrt 2 :=
            mul_le_mul_of_nonneg_left hz'.le (by positivity)
          _ = 2 * Real.sqrt u := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      calc
        |Real.sqrt t*z+y-x| = |Real.sqrt t*z+(y-x)| := by congr 1; ring
        _ ≤ |Real.sqrt t*z|+|y-x| := abs_add_le _ _
        _ < 2*Real.sqrt u+R*Real.sqrt u/2 := by
          rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
          linarith
        _ ≤ 3*R*Real.sqrt u/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) hsu.le]
    refine standard_normal_half.trans ?_
    change gaussianReal 0 1 S ≤ ∫⁻ z, testOne _ (Real.sqrt t*z+y) ∂gaussianReal 0 1
    rw [← lintegral_testOne _ hS]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ S
    · simp only [testOne,indicator_of_mem hz,indicator_of_mem (hsmall z hz),le_refl]
    · simp only [testOne,indicator_of_notMem hz,zero_le]
  · simp only [testOne,indicator_of_notMem hy,mul_zero,zero_le]

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.standard_normal_half
#print axioms SHEG14.FirstHit.heat_retention_half
