import Unified.RegularJumpClock
import Unified.ConvStableLinear

/-! Localization of a time-dependent test through the stopping instant.
Only the minimum with the observation horizon must be finite. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Stable Mild

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} {u : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {γ : ℝ} {g : Test} {I : ℝ≥0 → Ω → ℝ}

/-- The stopped amplitude is predictable even for stopping times with infinite values.
The localized integral agrees with the original at T on the event T ≤ τ. -/
theorem jump_stop (hu : Paths.PredictableField F.predictable u) (hg : Measurable g)
    (hi : Compensated D (timeMarkField γ u g) I)
    (T : ℝ≥0) (hτ : IsStoppingTime F τ) :
    ∃ J, Compensated D (markedSlice
      (fun ω s y => SheTheorem.stopField τ (Gaussian.integrand γ u g) s ω y) 0 T univ) J ∧
      ∀ ω, (T : WithTop ℝ≥0) ≤ τ ω → J T ω = I T ω := by
  have hfin (ω : Ω) : min (τ ω) (T : WithTop ℝ≥0) ≠ ⊤ :=
    (lt_of_le_of_lt (min_le_right ..) (WithTop.coe_lt_top _)).ne
  let σ := fun ω => (min (τ ω) (T : WithTop ℝ≥0)).untop (hfin ω)
  have he (ω : Ω) : (σ ω : WithTop ℝ≥0) = min (τ ω) (T : WithTop ℝ≥0) :=
    WithTop.coe_untop _ _
  have hs : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) := by
    simp_rw [he]
    exact hτ.min_const T
  have hj := hi.sub (hi.after_stop hs)
  refine ⟨_,hj.congr_field (markedSlice_pred
    (H := fun ω s y => SheTheorem.stopField τ (Gaussian.integrand γ u g) s ω y)
    ((Gaussian.predictable_integrand hu γ hg).stopField hτ) MeasurableSet.univ 0 T) ?_,?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (no_fixed_time a 0)] with z hz
    have ht : 0 < z.2.1 := lt_of_le_of_ne bot_le hz.symm
    have hx : z.2.1 ≤ σ z.1 ↔ (z.2.1 : WithTop ℝ≥0) ≤ τ z.1 ∧ z.2.1 ≤ T := by
      rw [← WithTop.coe_le_coe,he,le_min_iff,WithTop.coe_le_coe]
    simp only [Pi.sub_apply,markedSlice,indicator,mem_inter_iff,mem_univ,mem_preimage,
      mem_Ioc,ht,true_and,SheTheorem.stopField,Gaussian.integrand,timeMarkField,later,
      mem_ofPred_eq,← not_le,hx]
    by_cases hu : (z.2.1 : WithTop ℝ≥0) ≤ τ z.1 <;> by_cases hv : z.2.1 ≤ T <;>
      simp only [hu,hv,and_true,and_false,not_true_eq_false,not_false_eq_true,
        ite_true,ite_false,sub_self,sub_zero,zero_mul]
  · intro ω h
    have hσ : σ ω = T := WithTop.coe_eq_coe.mp ((he ω).trans (min_eq_right h))
    simp only [Pi.sub_apply,hσ,min_self,sub_self,sub_zero]

theorem jump_div (hi : Compensated D (timeMarkField γ u g) I) (c : ℝ) :
    Compensated D (timeMarkField γ u (fun p => g p / c)) (fun t ω => I t ω / c) := by
  convert hi.mul c⁻¹ using 1
  · ext z
    simp only [timeMarkField,div_eq_mul_inv]
    ring
  · ext t ω
    rw [div_eq_mul_inv,mul_comm]

end Unified.Regular
#print axioms Unified.Regular.jump_stop
#print axioms Unified.Regular.jump_div
