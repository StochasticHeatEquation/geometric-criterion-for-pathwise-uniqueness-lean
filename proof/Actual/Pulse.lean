import Actual.HeatGenerator
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem Stable
open scoped CompactlySupported

/-- An integrable superposition of heat pulses. The source measure can have
time atoms. We work pathwise and only discard the diagonal for a.e. time. -/
structure Pulse {ι : Type*} [MeasurableSpace ι] (ν : Measure ι) where
  s : ι → ℝ≥0
  y : ι → ℝ
  w : ι → ℝ
  time : Measurable s
  site : Measurable y
  weight : Measurable w
  finite : Integrable w ν

variable {ι : Type*} [MeasurableSpace ι] {ν : Measure ι} [SFinite ν] (S : Pulse ν)
    {t : ℝ}

def emission (t x : ℝ) (z : ι) := heatKernel (t - S.s z) (S.y z - x) * S.w z

def density (t x : ℝ) := ∫ z, emission S t x z ∂ν

def signal (f : ℝ →ᵇ ℝ) (t : ℝ) (z : ι) :=
  (Ici (S.s z : ℝ)).indicator (fun r => heat f (r - S.s z) (S.y z) * S.w z) t

def response (f : ℝ →ᵇ ℝ) (t : ℝ) := ∫ z, signal S f t z ∂ν

def accumulated (f : ℝ →ᵇ ℝ) (t : ℝ) :=
  ∫ z, (Ici (S.s z : ℝ)).indicator (fun _ => f (S.y z) * S.w z) t ∂ν

omit [SFinite ν] in
theorem emission_meas (t : ℝ) : Measurable (Function.uncurry (emission S t)) := by
  have hs := NNReal.continuous_coe.measurable.comp (S.time.comp
    (show Measurable (fun x : ℝ × ι => x.2) from measurable_snd))
  unfold Function.uncurry emission heatKernel
  apply Measurable.mul _ (S.weight.comp measurable_snd)
  apply Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub hs))
  · have hy := S.site.comp (show Measurable (fun x : ℝ × ι => x.2) from measurable_snd)
    fun_prop
  exact measurable_const

theorem emission_int (t : ℝ) : Integrable (Function.uncurry (emission S t)) (volume.prod ν) := by
  have hm := (emission_meas S t).aestronglyMeasurable (μ:=volume.prod ν)
  have h0 (z : ι) (hz : ¬ (S.s z:ℝ) < t) : (fun x => emission S t x z) = 0 := by
    ext x
    simp only [emission,heatKernel,ite_eq_right (mt sub_pos.mp hz),zero_mul,Pi.zero_apply]
  refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ fun z => ?_,?_⟩
  · change Integrable (fun x => emission S t x z)
    by_cases hz : (S.s z : ℝ) < t
    · exact (integrable_heatKernel_sub (sub_pos.mpr hz) (S.y z)).mul_const _
    rw [h0 z hz]
    exact integrable_zero _ _ _
  apply S.finite.norm.mono' ((emission_meas S t).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable)
  filter_upwards with z
  change ‖∫ x, ‖emission S t x z‖‖ ≤ ‖S.w z‖
  by_cases hz : (S.s z : ℝ) < t
  · simp only [emission,norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _),
      integral_mul_const,integral_heatKernel_sub (sub_pos.mpr hz),one_mul,norm_norm,le_refl]
  · have he := congrFun (h0 z hz)
    simp [he]

theorem density_int (f : ℝ →ᵇ ℝ) (t : ℝ) : Integrable fun x => density S t x * f x :=
  (emission_int S t).integral_prod_left.mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ (fun _ => f.norm_coe_le_norm _))

theorem projection (f : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume,
    (∫ x, density S t x * f x) = response S f t := by
  have hd : ∀ᵐ t : ℝ ∂volume, ∀ᵐ z ∂ν, t ≠ (S.s z:ℝ) := by
    refine (Measure.ae_ae_comm (p:=fun t z => t ≠ (S.s z:ℝ))
      (measurableSet_eq_fun measurable_fst
        (NNReal.continuous_coe.measurable.comp (S.time.comp measurable_snd))).compl).mpr ?_
    filter_upwards with z
    simp [ae_iff]
  filter_upwards [hd] with t ht
  have hi := (emission_int S t).mul_bdd
    (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ (fun _ => f.norm_coe_le_norm _))
  unfold density response
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (f:=fun x z => emission S t x z * f x) hi]
  apply integral_congr_ae
  filter_upwards [ht] with z hz
  rcases hz.lt_or_gt with h|h
  · simp [signal,emission,heatKernel,h.not_ge,not_lt.mpr (sub_nonpos.mpr h.le)]
  · rw [signal,indicator_of_mem (mem_Ici.mpr h.le),← kernel_test f h,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    simp only [emission,MildKernel.φ]
    ring

end SHEClosed.Actual.Limit
