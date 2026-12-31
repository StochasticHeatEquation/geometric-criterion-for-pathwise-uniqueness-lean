import Unified.Local16.HeatBiasTransport
import Unified.ConvRepresentation

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Conv Volterra SheTheorem

omit m in
theorem forcing_bound (c : Control a) (T : ℝ≥0) (u : Paths.Field Ω) (ω : Ω) (q : Plane) :
    |c.forcing T u ω q| ≤ c.rate * Conv.field T u ω q := by
  by_cases h : q.1 ∈ Ioc (0:ℝ) T
  · rw [forcing,indicator_of_mem h,Conv.field,indicator_of_mem
      (show q ∈ Prod.fst ⁻¹' Ioc (0:ℝ) T from h),spatial,one_mul]
    split_ifs
    · rw [abs_div,abs_mul,abs_of_pos c.duration,abs_of_nonneg (NNReal.coe_nonneg _),rate,
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (c.bounded _) (NNReal.coe_nonneg _)) c.duration.le
    · exact (abs_zero.le).trans (mul_nonneg c.rate_nn (NNReal.coe_nonneg _))
  · simp [forcing,Conv.field,h]

omit m in
theorem forcing_sign (c : Control a) (hl : 0 < l) (T : ℝ≥0) (u : Paths.Field Ω)
    (ω : Ω) (p q : Plane) :
    Volterra.kernel T p q * (factor c.rate q * c.forcing T u ω q) ≤
      c.rate * (Volterra.kernel T p q * (factor c.rate q * Conv.field T u ω q)) := by
  by_cases h : q.1 ∈ Ioc (0:ℝ) T
  · have hs := c.damped_correction hl q.1.toNNReal q.2 (u q.1.toNNReal ω q.2) (nn T p q)
    rw [(drift_mark a hl c.δ c.N c.γ _ _ (NNReal.coe_nonneg _)).2] at hs
    rw [forcing,indicator_of_mem h,Conv.field,indicator_of_mem
      (show q ∈ Prod.fst ⁻¹' Ioc (0:ℝ) T from h),spatial,one_mul,factor_eq,rate]
    linear_combination hs
  · simp [forcing,Conv.field,h]

def remainder (c : Control a) (hT : (T:ℝ) ≤ 1) (u : Paths.Field Ω) (ω : Ω) (U : Space) :=
  transport hT c.rate_nn (c.heatDrift T u T ω) - c.rate • op hT (discount c.rate_nn U)

theorem remainder_nonpos (c : Control a) (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (hT : (T:ℝ) ≤ 1) (ω : Ω) {U : Space} (he : Conv.field T u ω =ᵐ[volume] U) :
    ∀ᵐ p ∂volume, c.remainder hT u ω U p ≤ 0 := by
  let V := discount c.rate_nn U
  have hv : ⇑V =ᵐ[volume] fun q => factor c.rate q * Conv.field T u ω q :=
    (discount_ae c.rate_nn U).trans ((EventuallyEq.refl _ _).mul he.symm)
  unfold remainder
  filter_upwards [Lp.coeFn_sub (transport hT c.rate_nn (c.heatDrift T u T ω)) (c.rate • op hT V),
    c.transport_drift hu hT ω,Lp.coeFn_smul c.rate (op hT V),op_ae hT V] with p ha hb hc hd
  rw [ha,Pi.sub_apply,sub_nonpos,hb,hc,Pi.smul_apply,smul_eq_mul,hd,act,← integral_const_mul]
  have hi := (integrable_kernel T p V).const_mul c.rate
  have hm : Measurable (fun q => Volterra.kernel T p q * (factor c.rate q * c.forcing T u ω q)) :=
    ((Volterra.meas T).comp (measurable_prodMk_left (x := p))).mul
      ((show Measurable (factor c.rate) by unfold factor; fun_prop).mul (c.forcing_meas hu T ω))
  refine integral_mono_ae (hi.mono' hm.aestronglyMeasurable ?_) hi ?_
  · filter_upwards [hv] with q hq
    have hf : 0 < factor c.rate q := Real.exp_pos _
    rw [hq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (nn T p q),abs_mul,abs_of_pos hf]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (c.forcing_bound T u ω q) hf.le) (nn T p q)).trans_eq (by ring)
  · filter_upwards [hv] with q hq
    rw [hq]
    exact c.forcing_sign hl T u ω p q

end Unified.Local16.Control
