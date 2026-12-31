import Unified.RenewPRMBase
import Unified.RenewTranslate

/-! Count disagreement is controlled by the expected intensity of the
symmetric difference. No boundedness or monotonicity of times is needed. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal symmDiff
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index}
    (D : MarkedPRM a P F) {τ σ : Ω → ℝ≥0}

theorem mismatch_le (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hσ : IsStoppingTime F (fun ω ↦ (σ ω : WithTop ℝ≥0))) (A : Window a) :
    P {ω | shiftedMeasure D (σ ω) ω A.carrier ≠ shiftedMeasure D (τ ω) ω A.carrier} ≤
      ∫⁻ ω, intensity a (pushed (σ ω) A.carrier ∆ pushed (τ ω) A.carrier) ∂P := by
  let E := lifted σ A.carrier ∆ lifted τ A.carrier
  have hp : predSet F E := (lift_pred hσ A.measurable).symm (lift_pred hτ A.measurable)
  obtain ⟨hm,he⟩ := count_lift D hp
  have hb := meas_ge_le_lintegral_div hm (one_ne_zero : (1:ℝ≥0∞) ≠ 0) ENNReal.one_ne_top
  rw [div_one,he,Measure.prod_apply hp.meas] at hb
  refine (measure_mono_ae ?_).trans hb
  filter_upwards [D.unit_atoms] with ω hw
  intro hh
  by_contra! hlt
  have hz : D.N ω (Prod.mk ω ⁻¹' E) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hw] with p hp
    exact fun hm ↦ hlt.not_ge (hp.trans (measure_mono (singleton_subset_iff.mpr hm)))
  have heq : pushed (σ ω) A.carrier =ᵐ[D.N ω] pushed (τ ω) A.carrier :=
    measure_symmDiff_eq_zero_iff.mp hz
  apply hh
  rw [shiftedMeasure_eval D _ _ A.measurable,shiftedMeasure_eval D _ _ A.measurable]
  exact measure_congr heq

variable {d : ℕ → Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hd : ∀ n, IsStoppingTime F (fun ω ↦ (d n ω : WithTop ℝ≥0)))
    (hc : ∀ n, (range (d n)).Countable)
    (ht : ∀ ω, Tendsto (fun n ↦ d n ω) atTop (𝓝 (τ ω)))
include hτ hd hc ht

theorem bad_count_limit (A : Window a) :
    Tendsto (fun n ↦ P {ω | shiftedMeasure D (τ ω) ω A.carrier ≠
      (stoppedCount D (d n) A ω : ℝ≥0∞)}) atTop (𝓝 0) := by
  let V := fun n ω ↦ intensity a (pushed (d n ω) A.carrier ∆ pushed (τ ω) A.carrier)
  have hm (n) : Measurable (V n) :=
    measurable_measure_prodMk_left ((lift_pred (hd n) A.measurable).symm
      (lift_pred hτ A.measurable)).meas
  let b := intensity a A.carrier + intensity a A.carrier
  have hb (n) (ω) : V n ω ≤ b := by
    refine (measure_mono symmDiff_subset_union).trans ((measure_union_le ..).trans_eq ?_)
    rw [pushed_intensity _ _ A.measurable,pushed_intensity _ _ A.measurable]
  have hi : (∫⁻ _ : Ω, b ∂P) ≠ ∞ := by
    rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.add_ne_top.mpr ⟨A.finite,A.finite⟩
  have hl := tendsto_lintegral_filter_of_dominated_convergence (F := V) (f := fun _ ↦ 0)
    (fun _ ↦ b) (.of_forall hm) (.of_forall fun n ↦ ae_of_all _ (hb n)) hi
    (ae_of_all _ fun ω ↦ pushed_cont A (ht ω))
  rw [lintegral_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ ↦ bot_le) ?_
  intro n
  refine (measure_mono_ae ?_).trans (mismatch_le D hτ (hd n) A)
  filter_upwards [(stoppedPRM D (hd n) (hc n)).version A] with ω hw
  change shiftedMeasure D (d n ω) ω A.carrier = (stoppedCount D (d n) A ω : ℝ≥0∞) at hw
  exact fun hh he ↦ hh (he.symm.trans hw)

theorem stoppedCount_tendsto (A : Window a) :
    TendstoInMeasure P (fun n ↦ stoppedCount D (d n) A) atTop (shiftCount D τ A) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (bad_count_limit D hτ hd hc ht A) (fun _ ↦ bot_le) ?_
  intro n
  apply measure_mono
  intro ω hw he
  change ε ≤ dist (stoppedCount D (d n) A ω) (shiftCount D τ A ω) at hw
  simp [shiftCount,he,hε.not_ge] at hw

theorem shiftCount_version (A : Window a) :
    ∀ᵐ ω ∂P, shiftedMeasure D (τ ω) ω A.carrier = (shiftCount D τ A ω : ℝ≥0∞) := by
  apply ae_iff.mpr
  refine le_antisymm (ge_of_tendsto (bad_count_limit D hτ hd hc ht A)
    (Eventually.of_forall fun n ↦ measure_mono ?_)) bot_le
  intro ω hw he
  apply hw
  simp [shiftCount,he]

end Unified.Shift
#print axioms Unified.Shift.shifted_eval_meas
#print axioms Unified.Shift.shiftCount_meas
#print axioms Unified.Shift.stoppedCount_tendsto
#print axioms Unified.Shift.shiftCount_version
