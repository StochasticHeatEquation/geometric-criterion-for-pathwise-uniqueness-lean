import Unified.RenewTesting

/-! The moment density at each space-time point uses the same stochastic
interval as the driver. The stopping rule can include an initial mass cutoff. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}

def moment (P : Measure Ω) (τ : Ω → WithTop ℝ≥0) (u : Paths.Field Ω)
    (j : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω}, Clock.power u j ω p ∂P

end Unified.Regular
