import Actual.Construction
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}

variable {ι : Type*} [MeasurableSpace ι] {ν : Measure ι} [SFinite ν]

/-- Contribution of precisely the atoms born at the observation time. -/
def instant (S : Pulse ν) (t : ℝ≥0) (z : ι) : ℝ :=
  if S.s z = t then S.w z else 0

omit [SFinite ν] in
theorem instant_meas (S : Pulse ν) (t : ℝ≥0) : Measurable (instant S t) :=
  Measurable.ite (measurableSet_eq_fun S.time measurable_const) S.weight measurable_const

omit [SFinite ν] in
theorem instant_int (S : Pulse ν) (t : ℝ≥0) : Integrable (instant S t) ν := by
  refine S.finite.mono (instant_meas S t).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  by_cases h : S.s z = t <;> simp [instant,h]

/-- Fubini at a fixed slice. The heat kernel is zero at lag zero,
so the time diagonal must be added back to the density integral. -/
theorem diagonal (S : Pulse ν) (f : ℝ →ᵇ ℝ) (t : ℝ≥0) :
    (∫ x, density S t x * f x) + (∫ z, instant S t z * f (S.y z) ∂ν) =
      response S f t := by
  have hi := (emission_int S t).mul_bdd
    (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ (fun _ => f.norm_coe_le_norm _))
  have hj := (instant_int S t).mul_bdd
    (f.continuous.measurable.comp S.site).aestronglyMeasurable
    (ae_of_all _ (fun _ => f.norm_coe_le_norm _))
  unfold Limit.density response
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (f:=fun x z => emission S t x z * f x) hi]
  refine (MeasureTheory.integral_add hi.integral_prod_right hj).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  change (∫ x, emission S t x z * f x) + instant S t z * f (S.y z) = _
  rcases lt_trichotomy t (S.s z) with h|h|h
  · have h' := NNReal.coe_lt_coe.mpr h
    simp [signal,instant,emission,heatKernel,h'.not_ge,h.ne',not_lt.mpr (sub_nonpos.mpr h'.le)]
  · simp [instant,← h,signal,emission,heatKernel,heat_zero,mul_comm]
  · have h' := NNReal.coe_lt_coe.mpr h
    rw [instant,ite_eq_right h.ne,zero_mul,add_zero,signal,indicator_of_mem (mem_Ici.mpr h'.le),
      ← kernel_test f h',← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    simp only [emission,MildKernel.φ]
    ring

theorem no_diagonal (S : Pulse ν) (f : ℝ →ᵇ ℝ) (h : ∀ᵐ z ∂ν, S.s z ≠ t) :
    (∫ x, density S t x * f x) = response S f t := by
  have hz : (∫ z, instant S t z * f (S.y z) ∂ν) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h] with z hz
    simp [instant,hz]
  simpa only [hz,add_zero] using diagonal S f t

omit [SFinite ν] in
theorem one_step (S : Pulse ν) (r : ℝ) :
    response S 1 r = accumulated S 1 r := by
  simp [response,signal,accumulated,Mild.heat]

theorem no_rate_atom (L : Layer δ k) (t : ℝ≥0) :
    ∀ᵐ z ∂select L (intensity δ), z.1 ≠ t := by
  apply (ae_map_iff (relabel_meas L).aemeasurable
    (measurableSet_eq_fun measurable_fst measurable_const).compl).mpr
  exact ae_restrict_of_ae (show ∀ᵐ z : Point ∂intensity δ, z.1 ≠ t from
    ae_iff.mpr (by simpa using time_fibre_null δ t))

end SHEClosed.Actual.Slice
