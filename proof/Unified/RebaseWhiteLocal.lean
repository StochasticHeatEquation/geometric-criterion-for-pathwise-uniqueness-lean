import Unified.RebaseWhiteGrid

/-! One common sequence of path-energy stops gives agreement at every fixed
time. Continuity permits a single exceptional event for the entire path. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F G : Filtration ℝ≥0 m} {H : ℝ≥0 → Ω → ℝ → ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]

theorem compare_white_integral (W : WhiteNoise P F) (V : WhiteNoise Q G)
    (hFG : F ≤ G) {c : ℝ≥0∞} (hc : c < ∞) (hQ : Q ≤ c • P) (hv : V.value = W.value)
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H) :
    ∀ᵐ ω ∂Q, ∀ t, localIntegral W h hl t ω =
      localIntegral V (white_pred_mono hFG h) (white_local_mono hc hQ hl) t ω := by
  have k := white_pred_mono hFG h
  have kl := white_local_mono hc hQ hl
  have ha := (Measure.absolutelyContinuous_of_le_smul hQ).ae_le
  have he (t : ℝ≥0) : ∀ᵐ ω ∂Q, localIntegral W h hl t ω = localIntegral V k kl t ω := by
    have hs (n : ℕ) :
        (integralUpTo W (h.stopField (h.isStoppingTime_energyStop n))
          (h.memLp_energyStop n) t : Ω → ℝ) =ᵐ[Q]
        (integralUpTo V (k.stopField (k.isStoppingTime_energyStop n))
          (k.memLp_energyStop n) t : Ω → ℝ) :=
      WhiteTransport.compare hFG hc hQ W V hv
        ((h.stopField (h.isStoppingTime_energyStop n)).timeWindow 0 t)
        (timeWindow_memLp (h.memLp_energyStop n) 0 t)
        (timeWindow_memLp (k.memLp_energyStop n) 0 t)
    filter_upwards [(kl.isLocalizingSequence k).tendsto_top,ae_all_iff.mpr hs,
      (ae_all_iff.mpr fun n => (localIntegral_spec W h hl).1.2 n t).filter_mono ha,
      ae_all_iff.mpr fun n => (localIntegral_spec V k kl).1.2 n t] with ω hw hi hu hj
    obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    have heq := (hu n).trans ((hi n).trans (hj n).symm)
    rw [stoppedProcess_eq_of_le hn.le,stoppedProcess_eq_of_le hn.le] at heq
    exact heq
  filter_upwards [ae_all_iff.mpr fun n => he (denseSeq ℝ≥0 n)] with ω hw
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec W h hl).1.1 ω) ((localIntegral_spec V k kl).1.1 ω) (funext hw))

end Unified.Shift
