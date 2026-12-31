import Unified.DotTakeover.Halfline.HalflineKilledBound
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed
theorem excessive_weighted {u : Driven.Profile} (hm : Measurable (Function.uncurry u))
    (he : Excessive u) {C : ℝ} (hC : 0 ≤ C) (t x : ℝ) :
    IntegrableOn (fun r => Real.exp (-C*(t-r))*smoothed u t x r) (Ioo 0 t) := by
  have m : Measurable (smoothed u t x) :=
    (smoothed_measurable hm t).comp (f:=fun r => (x,r)) (measurable_const.prodMk measurable_id)
  have hi : IntegrableOn (fun _ => ‖u t x‖) (Ioo 0 t) := integrableOn_const (by simp)
  refine hi.mono' ((by fun_prop : Measurable (fun r => Real.exp (-C*(t-r)))).mul m).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hpos : 0 ≤ smoothed u t x r := integral_nonneg fun y =>
    mul_nonneg (heatKernel_nonneg _ _) (he.pos r hr.1 y)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos),Real.norm_of_nonneg (he.pos t (hr.1.trans hr.2) x)]
  exact (mul_le_of_le_one_left hpos (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (sub_nonneg.mpr hr.2.le)))).trans (he.le t r hr x)

theorem excessive_const_mul {u : Driven.Profile} {a : ℝ} (ha : 0 ≤ a) (he : Excessive u) :
    Excessive (fun r y => a*u r y) := by
  refine ⟨fun r hr y => mul_nonneg ha (he.pos r hr y),?_,?_⟩
  · intro t r hr x
    simp_rw [mul_left_comm _ a]
    exact (he.space t r hr x).const_mul a
  · intro t r hr x
    unfold smoothed
    simp_rw [mul_left_comm _ a]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (he.le t r hr x) ha

theorem damp_add_excessive {u v : Driven.Profile} {C : ℝ} (hC : 0 ≤ C)
    (hu : Excessive u) (hv : Excessive v)
    (mu : Measurable (Function.uncurry u)) (mv : Measurable (Function.uncurry v)) (t x : ℝ) :
    damp C (fun r y => u r y + v r y) t x = damp C u t x + damp C v t x := by
  unfold damp
  rw [← integral_add (excessive_weighted mu hu hC t x) (excessive_weighted mv hv hC t x)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  unfold smoothed
  simp_rw [mul_add]
  rw [integral_add (hu.space t r hr x) (hv.space t r hr x)]
  ring

theorem damp_heat_start (μ : FiniteMeasure ℝ) (C t x : ℝ) (hC : 0 ≤ C) :
    damp C (fun r y => C*HeatStart.evolve μ r y) t x =
      HeatStart.evolve μ t x - Real.exp (-C*t)*HeatStart.evolve μ t x := by
  by_cases ht : 0 < t
  · have h := damp_affine_integral C (HeatStart.evolve μ t x) 0 ht
    simp only [zero_mul,add_zero] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    unfold smoothed
    simp_rw [mul_left_comm _ C]
    rw [integral_const_mul,HeatStart.semigroup μ (sub_pos.mpr hr.2) hr.1,sub_add_cancel]
    ring
  · simp [damp,HeatStart.evolve,heatKernel,ht,Ioo_eq_empty_of_le (le_of_not_gt ht)]

#print axioms excessive_weighted
#print axioms damp_add_excessive
#print axioms damp_heat_start
end SHEClosed.Actual.Takeover.Halfline
