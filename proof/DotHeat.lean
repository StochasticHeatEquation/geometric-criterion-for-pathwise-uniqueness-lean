import DotFullDriver
import SheTheorem.HeatKernel

/-! The bounded Borel heat multiplier from the recorded-integral
statement, including its strict time cutoff, with no continuity of f. -/
open MeasureTheory ProbabilityTheory Set SheTheorem
open SHEClosed.Actual.PathSpace.DotFinite
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Recorded
variable {N : ℕ} {f : ℝ → ℝ}

def heatTest (t : ℝ) (f : ℝ → ℝ) (z : QT N) :=
  if z.val.1 < t then ∫ y, f y * heatKernel (t-z.val.1) (z.val.2-y) else 0

theorem heatTest_pdf (t : ℝ) (z : QT N) (hz : z.val.1 < t) :
    heatTest t f z = ∫ y, f y * gaussianPDFReal z.val.2 ⟨t-z.val.1,(sub_pos.mpr hz).le⟩ y := by
  simp only [heatTest,if_pos hz,heatKernel_sub_eq_gaussianPDFReal (sub_pos.mpr hz)]

theorem heatTest_meas (t : ℝ) (hf : Measurable f) :
    Measurable (heatTest (N:=N) t f) := by
  have hs : Measurable (fun z : QT N => z.val.1) := measurable_fst.comp measurable_subtypeVal
  have hx : Measurable (fun z : QT N => z.val.2) := measurable_snd.comp measurable_subtypeVal
  have hk : Measurable (fun p : QT N × ℝ =>
      heatKernel (t-p.1.val.1) (p.1.val.2-p.2)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub
      (hs.comp measurable_fst)))
    · fun_prop
    · exact measurable_const
  exact Measurable.ite (measurableSet_lt hs measurable_const)
    (((hf.comp measurable_snd).mul hk).stronglyMeasurable.integral_prod_right'
      (ν:=(volume : Measure ℝ))).measurable measurable_const

theorem heatTest_bound (t : ℝ) (hb : Bornology.IsBounded (range f)) :
    Bornology.IsBounded (range (heatTest (N:=N) t f)) := by
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  apply (Metric.isBounded_closedBall (x:=(0:ℝ)) (r:=max C 0)).subset
  rintro _ ⟨z,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,heatTest]
  split_ifs with hz
  · have ht := sub_pos.mpr hz
    refine le_trans (norm_integral_le_of_norm_le
      ((integrable_heatKernel_sub ht z.val.2).const_mul C) ?_) ?_
    · filter_upwards with y
      rw [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg ..)]
      exact mul_le_mul_of_nonneg_right (hC _ (mem_range_self y)) (heatKernel_nonneg ..)
    · rw [integral_const_mul,integral_heatKernel_sub ht,mul_one]
      exact le_max_left _ _
  · rw [norm_zero]
    exact le_max_right _ _

theorem heatTest_good (t : ℝ) (hf : Measurable f) (hb : Bornology.IsBounded (range f)) :
    Measurable (heatTest (N:=N) t f) ∧ Bornology.IsBounded (range (heatTest (N:=N) t f)) :=
  ⟨heatTest_meas t hf,heatTest_bound t hb⟩

end DotIntegrals.Recorded
end
