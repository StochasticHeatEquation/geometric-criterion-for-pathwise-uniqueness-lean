import SheTheorem.LocalIntegral

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]

/-- A single continuous version for all deterministic horizons, with
the agreement on each pre-stop event stated at that horizon. -/
def GridStopRule (W : WhiteNoise P F) : Prop :=
  ∀ {H : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F H) (hl : LocallySquareIntegrable P H)
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime F τ)
    (hi : MemLp (zeroExtendField (stopField τ H)) 2 (volume.prod (P.prod volume))),
    ∃ Y : ℝ≥0 → Ω → ℝ, Martingale Y F P ∧ (∀ ω, Continuous (fun t => Y t ω)) ∧
      (∀ t, Y t =ᵐ[P] integralUpTo W (h.stopField ht) hi t) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω → localIntegral W h hl t ω = Y t ω

end Unified.Theory12
