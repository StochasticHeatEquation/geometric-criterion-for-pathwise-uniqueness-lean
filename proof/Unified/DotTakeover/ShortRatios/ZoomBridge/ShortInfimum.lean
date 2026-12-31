import Unified.DotTakeover.ShortRatios.ZoomBridge.ShortExact

noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem Unified
open scoped NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.ZoomBridge
universe v

/-- The infimum of the actual indicator integrals, including the end c = 1. -/
theorem short_indicator {α γ b L : ℝ} {K : Law} (a : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (hL : 0 < L) (ne : (region L).Nonempty) :
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧ ∀ c ∈ Icc b 1,
      p ≤ ⨅ μ : ↥(region L),
        ∫ ν, (region M).indicator (1 : FM → ℝ) ν
          ∂full K (powerIndex α γ) c μ.val := by
  have hit := (Group12.short_ratios a hb).2.1
  obtain ⟨M,p,hm,hp,h⟩ := hit L hL ne
  let _ : Nonempty ↥(region L) := ne.to_subtype
  refine ⟨M,p,hm,hp,fun c hc => le_ciInf fun μ => ?_⟩
  have rd := ((actual_states a).1 μ.val).heat c ⟨hb.1.trans_le hc.1,hc.2⟩
  let _ : IsProbabilityMeasure (full K (powerIndex α γ) c μ.val) :=
    ⟨full_mass (powerIndex α γ) μ.val rd⟩
  rw [integral_indicator_one (region_meas M)]
  exact (ENNReal.toReal_ofReal hp.le).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) (h c hc μ.val μ.property))

end SHEUnified.ZoomBridge
end
#check @SHEUnified.ZoomBridge.short_indicator
#print axioms SHEUnified.ZoomBridge.short_indicator
