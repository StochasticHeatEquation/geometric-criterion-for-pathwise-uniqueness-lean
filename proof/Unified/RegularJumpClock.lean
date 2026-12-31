import Unified.RegularBase
import Unified.TailResidual

/-! Tonelli identity for the predictable amplitude stopped on the closed right endpoint. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} {u : Paths.Field Ω}

theorem stopped_clock_mean (hu : Paths.PredictableField F.predictable u)
    (hτ : IsStoppingTime F τ) {γ a : ℝ} (hγ : 0 ≤ γ) (ha : 0 < a)
    {g : Mild.Test} (hg : Measurable g) (T : ℝ≥0) :
    (∫⁻ ω, Tail.clock a 0 T (SheTheorem.stopField τ (Gaussian.integrand γ u g)) ω ∂P) =
      ∫⁻ p, ENNReal.ofReal |g (p.1.toNNReal,p.2)| ^ a * moment P τ u (a*γ) p ∂Clock.spaceTime T := by
  let H := SheTheorem.stopField τ (Gaussian.integrand γ u g)
  have hp : Tail.Pred F H := (Gaussian.predictable_integrand hu γ hg).stopField hτ
  have hm : Measurable (fun z : Ω × ℝ × ℝ => ‖H z.2.1.toNNReal z.1 z.2.2‖ₑ ^ a) :=
    hp.meas.eNorm.pow_const _
  have he (ω : Ω) : Tail.clock a 0 T H ω =
      ∫⁻ p : ℝ × ℝ, ‖H p.1.toNNReal ω p.2‖ₑ ^ a ∂Clock.spaceTime T := by
    simpa only [NNReal.coe_zero,Clock.spaceTime] using Tail.prod_clock hp a 0 T ω
  change (∫⁻ ω, Tail.clock a 0 T H ω ∂P) = _
  simp_rw [he]
  let : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  have ht : ∀ᵐ p : ℝ × ℝ ∂Clock.spaceTime T, 0 < p.1.toNNReal := by
    unfold Clock.spaceTime
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p h
    exact Real.toNNReal_pos.mpr h.1
  filter_upwards [ht] with p h
  erw [moment, ← lintegral_indicator (f := fun ω => Clock.power u (a*γ) ω p) (F.le _ _ (hτ.measurableSet_ge p.1.toNNReal)),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg ha.le ENNReal.ofReal_ne_top).ne]
  apply lintegral_congr
  intro ω
  by_cases hw : (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω
  · simp only [H, SheTheorem.stopField,h,hw,and_self,ite_true,Gaussian.integrand,
      indicator_of_mem (show ω ∈ {w | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ w} from hw),
      Clock.power,Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg
        (NNReal.coe_nonneg _) _), ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hγ,ENNReal.ofReal_coe_nnreal,
      ENNReal.mul_rpow_of_nonneg _ _ ha.le, ← ENNReal.rpow_mul, mul_comm γ a]
  · simp only [H, SheTheorem.stopField,h,hw,and_false,ite_false,
      indicator_of_notMem (show ω ∉ {w | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ w} from hw),
      mul_zero, eNorm_zero, ENNReal.zero_rpow_of_pos ha]

end Unified.Regular
#print axioms Unified.Regular.stopped_clock_mean
