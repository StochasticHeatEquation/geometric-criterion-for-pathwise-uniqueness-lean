import Unified.RenewWalshBlocks
import Unified.RenewWalshStop

/-! Random time translation for local Walsh integrals on the original sample
space. The noise identification is only required on deterministic rectangles.
The null set in the conclusion is independent of the evaluation time. -/

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {H : ℝ≥0 → Ω → ℝ → ℝ}

open TopologicalSpace Transport Unified.Gaussian Unified.Gaussian.TailWalsh
variable [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
  {hτ} {V : WhiteNoise P (filtration hτ)}

theorem RectShift.localIntegral_shift_at (hr : RectShift hτ W V)
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, localIntegral V (realField hτ h) (local_shift τ hl) t ω =
      localIntegral W h hl (τ ω+t) ω - localIntegral W h hl (τ ω) ω := by
  have hs : PredictableField (filtration hτ) (shiftH τ H) := realField hτ h
  have stageEq (n : ℕ) : ∀ᵐ ω ∂P, (↑(τ ω+t) : WithTop ℝ≥0) ≤ energyStop H n ω →
      localIntegral V hs (local_shift τ hl) t ω =
      localIntegral W h hl (τ ω+t) ω - localIntegral W h hl (τ ω) ω := by
    have hn := h.isStoppingTime_energyStop n
    have hm := h.memLp_energyStop (P:=P) n
    have hk := residual_stop hτ hn
    have hf := shifted_mem hτ hn hm
    have he := transfer hτ hr ((hs.stopField hk).timeWindow 0 t) (timeWindow_memLp hf 0 t)
      (clipped_pred (h.stopField hn) hτ (stopping hτ t))
      (clipped_mem hτ (stopping hτ t) hm) (shifted_window τ (energyStop H n) H t)
    filter_upwards [localIntegral_agrees_stop V hs (local_shift τ hl) hk hf t,
      terminal_clipped hτ W h hl n t] with ω hw hj ht
    have hle : (↑t : WithTop ℝ≥0) ≤ residual τ (energyStop H n) ω := by
      rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with hz|hp
      · subst t; exact bot_le
      exact (residual_pos hp).mpr ht
    rw [hw hle, integralUpTo, he, hj, stoppedProcess_eq_of_le ht,
      stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr le_self_add).trans ht)]
  filter_upwards [(hl.isLocalizingSequence h).tendsto_top, ae_all_iff.mpr stageEq] with ω hw he
  obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top (τ ω+t)))).exists
  exact he n hn.le

theorem RectShift.localIntegral_shift (hr : RectShift hτ W V)
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral V (realField hτ h) (local_shift τ hl) t ω =
      localIntegral W h hl (τ ω+t) ω - localIntegral W h hl (τ ω) ω := by
  filter_upwards [ae_all_iff.mpr fun n => hr.localIntegral_shift_at h hl (denseSeq ℝ≥0 n)]
    with ω hw
  have hc := (localIntegral_spec W h hl).1.1 ω
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec V (realField hτ h) (local_shift τ hl)).1.1 ω)
    ((hc.comp (continuous_const.add continuous_id)).sub continuous_const) (funext hw))

end Unified.Shift

#print axioms Unified.Shift.pathEnergy_shift
#print axioms Unified.Shift.local_shift
#print axioms Unified.Shift.Transport.transfer
#print axioms Unified.Shift.RectShift.localIntegral_shift
