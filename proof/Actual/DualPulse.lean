import Actual.StripKernel
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

variable {ι : Type*} [MeasurableSpace ι] {ν : Measure ι} (S : Pulse ν) (w : H T)

def weightPair (z : Plane) (i : ι) := emission S z.1 z.2 i * w z

theorem pulse_bound (i : ι) :
    (∫ z, ‖weightPair S w z i‖ ∂Clock.spaceTime T) ≤
      ‖kernel T (S.s i) (S.y i)‖ * ‖w‖ * ‖S.w i‖ := by
  let W := (Lp.memLp w).norm.toLp _
  have he : ‖W‖ = ‖w‖ := by rw [Lp.norm_toLp,Lp.norm_def,eLpNorm_norm _ (Lp.stronglyMeasurable w).aestronglyMeasurable]
  have h : (∫ z, ‖weightPair S w z i‖ ∂Clock.spaceTime T) =
      ⟪kernel T (S.s i) (S.y i),W⟫ * ‖S.w i‖ := by
    rw [L2.inner_def,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [kernel_ae T (S.s i) (S.y i),(Lp.memLp w).norm.coeFn_toLp] with z hz hw
    simp only [weightPair,emission,norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _),
      Real.inner_apply,hz,show W z = ‖w z‖ from hw]
    ring
  rw [h,← he]
  exact mul_le_mul_of_nonneg_right (real_inner_le_norm ..) (norm_nonneg _)

theorem weight_meas : Measurable (Function.uncurry (weightPair S w)) := by
  have ht := NNReal.continuous_coe.measurable.comp (S.time.comp
    (show Measurable (fun z : Plane × ι => z.2) from measurable_snd))
  have hy := S.site.comp (show Measurable (fun z : Plane × ι => z.2) from measurable_snd)
  apply Measurable.mul _ ((Lp.stronglyMeasurable w).measurable.comp measurable_fst)
  apply Measurable.mul _ (S.weight.comp measurable_snd)
  unfold heatKernel
  exact Measurable.ite (measurableSet_lt measurable_const ((measurable_fst.comp measurable_fst).sub ht))
    (by fun_prop) measurable_const

variable [SFinite ν]

theorem weighted_int : Integrable (Function.uncurry (weightPair S w)) ((Clock.spaceTime T).prod ν) := by
  have hm := (weight_meas S w).aestronglyMeasurable (μ:=(Clock.spaceTime T).prod ν)
  refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ fun i => ?_,?_⟩
  · refine (((Lp.memLp (kernel T (S.s i) (S.y i))).integrable_mul (Lp.memLp w)).mul_const (S.w i)).congr ?_
    filter_upwards [kernel_ae T (S.s i) (S.y i)] with z hz
    simp only [Function.uncurry,weightPair,emission,Pi.mul_apply,hz]
    ring
  obtain ⟨R,_,hR⟩ := kernel_bounded T
  apply (S.finite.norm.const_mul (R * ‖w‖)).mono' (weight_meas S w).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  filter_upwards with i
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact (pulse_bound S w i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hR _ _) (norm_nonneg _)) (norm_nonneg _))

theorem pulse_inner :
    Integrable (fun z : Plane => density S z.1 z.2 * w z) (Clock.spaceTime T) ∧
    (∫ z, density S z.1 z.2 * w z ∂Clock.spaceTime T) =
      ∫ i, ⟪w,kernel T (S.s i) (S.y i)⟫ * S.w i ∂ν := by
  have hi := weighted_int S w
  have he : (fun z : Plane => density S z.1 z.2 * w z) = fun z => ∫ i, weightPair S w z i ∂ν := by
    funext z
    rw [Limit.density,← integral_mul_const]
    rfl
  rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with i
  rw [L2.inner_def,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [kernel_ae T (S.s i) (S.y i)] with z hz
  simp only [weightPair,emission,Real.inner_apply,hz]
  ring

end SHEClosed.Actual.Tight
