import Unified.L15Boundary.Consequences
import Unified.L15Boundary.PaperSpectrum

/-! The R15 definitions have one owner, including when the spectral
assembly and the two-centre estimates are both imported. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section

namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    {K : Law} {Φ : FM → ℝ} {α γ k T ρ A D θ M b : ℝ}

open Unified.Theory14

/-- No spectral sub-estimates or support hypotheses are supplied. -/
theorem boundaries_of_paper {G : Measure ℝ → ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{v} α γ K ρ Φ G) :
    BoundaryConclusions.{v} K α γ ρ Φ :=
  boundaries_of_spectrum (law_of_paper ha hg w) (spectrum_of_paper w)

end SHEUnified.BoundaryFive
