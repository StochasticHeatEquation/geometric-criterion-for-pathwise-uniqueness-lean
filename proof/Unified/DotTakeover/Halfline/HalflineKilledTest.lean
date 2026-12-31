import Unified.DotTakeover.Halfline.HalflinePointwiseKilled
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven SHEClosed.Actual.Limit SHEClosed.Actual.Slice
variable {H : Set ℝ} {d : ℝ}
def readKilled (H : Set ℝ) (d : ℝ) (f : ℝ →ᵇ ℝ) (t y : ℝ) :=
  ∫ x, killed H d t x y * f x

theorem killed_all_bounds (side : H = Ioi d ∨ H = Iio d) (t x y : ℝ) :
    killed H d t x y ∈ Icc 0 (heatKernel t (x-y)) := by
  by_cases ht : 0 < t
  · exact killed_bounds side ht x y
  · simp [killed,heatKernel,ht]

theorem killed_test_meas (mh : MeasurableSet H) (f : ℝ →ᵇ ℝ) :
    Measurable (fun q : ℝ × ℝ => readKilled H d f q.1 q.2) := by
  have hm := (km mh d (u:=fun q : (ℝ × ℝ) × ℝ => q.1.1)
    (x:=fun q => q.2) (y:=fun q => q.1.2) (by fun_prop) (by fun_prop) (by fun_prop)).mul
      (f.continuous.measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
theorem killed_test_integrable (side : H = Ioi d ∨ H = Iio d) (f : ℝ →ᵇ ℝ) (t y : ℝ) :
    Integrable (fun x => killed H d t x y * f x) := by
  by_cases ht : 0 < t
  · have hm := (km (open_side side).measurableSet d (u:=fun _ : ℝ => t)
      (x:=id) (y:=fun _ => y) measurable_const measurable_id measurable_const).mul f.continuous.measurable
    have hi : Integrable (fun x => heatKernel t (x-y) * ‖f‖) := by
      simp_rw [← neg_sub y _,heatKernel_neg]
      exact (integrable_heatKernel_sub ht y).mul_const _
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    obtain ⟨h₁,h₂⟩ := killed_bounds side ht x y
    rw [norm_mul,Real.norm_of_nonneg h₁]
    exact mul_le_mul h₂ (f.norm_coe_le_norm _) (norm_nonneg _) (heatKernel_nonneg _ _)
  · simp [killed,heatKernel,ht]
theorem killed_test_bound (side : H = Ioi d ∨ H = Iio d) (f : ℝ →ᵇ ℝ) (t y : ℝ) :
    ‖readKilled H d f t y‖ ≤ ‖f‖ := by
  by_cases ht : 0 < t
  · refine (norm_integral_le_integral_norm _).trans ?_
    have hi : Integrable (fun x => heatKernel t (x-y) * ‖f‖) := by
      simp_rw [← neg_sub y _,heatKernel_neg]
      exact (integrable_heatKernel_sub ht y).mul_const _
    refine (integral_mono (killed_test_integrable side f t y).norm hi (fun x => ?_)).trans_eq ?_
    · obtain ⟨h₁,h₂⟩ := killed_bounds side ht x y
      rw [norm_mul,Real.norm_of_nonneg h₁]
      exact mul_le_mul h₂ (f.norm_coe_le_norm _) (norm_nonneg _) (heatKernel_nonneg _ _)
    · simp_rw [← neg_sub y _,heatKernel_neg]
      rw [integral_mul_const,integral_heatKernel_sub ht,one_mul]
  · simp [readKilled,killed,heatKernel,ht]
def endKilledTest (H : Set ℝ) (d : ℝ) (t : ℝ≥0) (f : ℝ →ᵇ ℝ) : Unified.Mild.Test :=
  fun z => (Ioi (0:ℝ≥0)).indicator (fun r => readKilled H d f (t-r) z.2) z.1

theorem killed_good (side : H = Ioi d ∨ H = Iio d) (t : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    Unified.Mild.Good (endKilledTest H d t f) := by
  refine ⟨?_,‖f‖,fun z => ?_⟩
  · have m := ((killed_test_meas (d:=d) (open_side side).measurableSet f).comp
      (f:=fun z : ℝ≥0 × ℝ => ((t:ℝ)-z.1,z.2)) (by fun_prop)).indicator
        (measurable_fst (measurableSet_Ioi (a:=(0:ℝ≥0))))
    convert m using 1
    funext z
    by_cases h : 0 < z.1 <;> simp [endKilledTest,Set.indicator,h]
  by_cases h : 0 < z.1
  · rw [endKilledTest,indicator_of_mem h]
    exact killed_test_bound side f _ _
  · simp [endKilledTest,h]

theorem killed_test_nonpos (f : ℝ →ᵇ ℝ) {t : ℝ} (ht : ¬0 < t) (y : ℝ) :
    readKilled H d f t y = 0 := by simp [readKilled,killed,heatKernel,ht]

theorem killed_within {t : ℝ≥0} {n : ℕ} (ht : t < n) (f : ℝ →ᵇ ℝ) :
    Within n (endKilledTest H d t f) := by
  intro z hz
  by_cases h0 : 0 < z.1
  · have h : ¬0 < (t:ℝ)-z.1 := by
      have hz' : ¬ z.1 < (n:ℝ≥0) := fun hh => hz ⟨h0,hh⟩
      exact not_lt.mpr (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (ht.le.trans (le_of_not_gt hz'))))
    simp [endKilledTest,killed_test_nonpos f h]
  · simp [endKilledTest,h0]

#print axioms killed_good
#print axioms killed_within
end SHEClosed.Actual.Takeover.Halfline
