import L13Cov
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/- Weighted conditional estimates. The multiplier of a future increment
   can be an arbitrary function measurable at its left endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Coordinate
open OrderChain.Smooth (Frame)
set_option maxHeartbeats 700000

variable (R : Frame) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {A : Set Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)

theorem inc_meas (i : Fin R.width) (s t : ℝ≥0) : Measurable (inc R W i s t) :=
  (((adapted R W i) t).measurable.mono (F.le t) le_rfl).sub
    (((adapted R W i) s).measurable.mono (F.le s) le_rfl)

theorem inc_cond (i : Fin R.width) (hst : s ≤ t) : P[inc R W i s t | F s] =ᵐ[P] 0 := by
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s)
    ((inc_mem R W i hst).integrable (by norm_num))
  · intro _ _ _
    exact integrable_zero _ _ _
  · intro A ha _
    rw [centered R W i hst ha]
    exact integral_zero _ _
  exact aestronglyMeasurable_const

theorem weighted_zero (i : Fin R.width) (hst : s ≤ t) {v : Ω → ℝ}
    (hv : Measurable[F s] v) (hi : Integrable (v * inc R W i s t) P) :
    ∫ ω, v ω * inc R W i s t ω ∂P = 0 := by
  have he := condExp_mul_of_stronglyMeasurable_left hv.stronglyMeasurable hi
    ((inc_mem R W i hst).integrable (by norm_num))
  change ∫ ω, (v * inc R W i s t) ω ∂P = 0
  rw [← integral_condExp (F.le s)]
  refine Eq.trans (integral_congr_ae ?_) (integral_zero _ _)
  filter_upwards [he,inc_cond R W i hst] with ω hw hz
  rw [hw,Pi.mul_apply,hz,Pi.zero_apply,mul_zero]

lemma event_sq (i : Fin R.width) (hst : s ≤ t) (ha : MeasurableSet[F s] A) :
    (∫⁻ ω in A, ‖inc R W i s t ω‖ₑ ^ 2 ∂P) =
      ENNReal.ofReal ((t:ℝ)-s) * P A := by
  have he : (∫ ω in A, inc R W i s t ω ^ 2 ∂P) = ((t:ℝ)-s) * P.real A := by
    simpa [sq] using conditional_covariance R W i i hst ha
  have he' := congrArg ENNReal.ofReal he
  rw [ofReal_integral_eq_lintegral_ofReal (inc_mem R W i hst).integrable_sq.integrableOn
    (ae_of_all _ fun _ => sq_nonneg _),ENNReal.ofReal_mul
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P A)] at he'
  refine Eq.trans (lintegral_congr ?_) he'
  intro ω
  rw [← Real.eNorm_of_nonneg (sq_nonneg _),eNorm_pow]

theorem weighted_sq (i : Fin R.width) (hst : s ≤ t) {v : Ω → ℝ≥0∞}
    (hv : Measurable[F s] v) :
    (∫⁻ ω, ‖inc R W i s t ω‖ₑ ^ 2 * v ω ∂P) =
      ENNReal.ofReal ((t:ℝ)-s) * ∫⁻ ω, v ω ∂P := by
  let w := fun ω => ‖inc R W i s t ω‖ₑ ^ 2
  let c := ENNReal.ofReal ((t:ℝ)-s)
  have hw : Measurable w := (inc_meas R W i s t).eNorm.pow_const _
  have he : (P.withDensity w).trim (F.le s) = (c • P).trim (F.le s) := by
    apply @Measure.ext Ω (F s)
    intro A ha
    rw [trim_measurableSet_eq (F.le s) ha, trim_measurableSet_eq (F.le s) ha,
      withDensity_apply _ (F.le s _ ha),Measure.smul_apply]
    exact event_sq R W i hst ha
  change (∫⁻ ω, (w * v) ω ∂P) = c * ∫⁻ ω, v ω ∂P
  rw [← lintegral_withDensity_eq_lintegral_mul P hw (hv.mono (F.le _) le_rfl),
    ← lintegral_trim (F.le s) hv,he,lintegral_trim (F.le s) hv,lintegral_smul_measure]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem adapted_isometry (i : Fin R.width) (hst : s ≤ t) {x : Ω → E}
    (hx : Measurable[F s] x) :
    (∫⁻ ω, ‖inc R W i s t ω • x ω‖ₑ ^ 2 ∂P) =
      ENNReal.ofReal ((t:ℝ)-s) * ∫⁻ ω, ‖x ω‖ₑ ^ 2 ∂P := by
  have hv : Measurable[F s] (fun ω => ‖x ω‖ₑ ^ 2) := by
    let : MeasurableSpace Ω := F s
    exact hx.eNorm.pow_const (2:ℕ)
  refine Eq.trans (lintegral_congr ?_) (weighted_sq R W i hst hv)
  intro ω
  rw [← ofReal_norm,norm_smul,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm,mul_pow]

theorem adapted_mem (i : Fin R.width) (hst : s ≤ t) {x : Ω → E}
    (hx : Measurable[F s] x) (hm : MemLp x 2 P) :
    MemLp (fun ω => inc R W i s t ω • x ω) 2 P := by
  have h := ENNReal.pow_ne_top (n:=2) hm.eLpNorm_lt_top.ne
  rw [Unified.Theory10.lp_sq hm.aestronglyMeasurable] at h
  have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=(t:ℝ)-s)) h
  rw [← adapted_isometry R W i hst hx] at hf
  have ha : Measurable (fun ω => inc R W i s t ω • x ω) :=
    (inc_meas R W i s t).smul (hx.mono (F.le _) le_rfl)
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    ha.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] using lt_top_iff_ne_top.mpr hf

end OrderChain.Coordinate
#check OrderChain.Coordinate.adapted_isometry
#print axioms OrderChain.Coordinate.weighted_zero
#print axioms OrderChain.Coordinate.adapted_isometry
