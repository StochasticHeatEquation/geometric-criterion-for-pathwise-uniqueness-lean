import EWhiteResidual
import G19DualStage

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]
    {R : Twice P → Δ} {κ : Kernel Ω (Space × Δ)} [IsMarkovKernel κ]

open SHEClosed.Joint SHEClosed.Conditional Unified.Mild
/-- The same heat duality test handles the deterministic initial term, every
emission time and every consistent strip representative in the white case. -/
theorem heat_test (ν : FiniteMeasure ℝ) : WhiteHeatTest ν := by
  intro f hf q hp
  obtain ⟨T,hT⟩ := exists_nat_ge (q:ℝ)
  have hqt : (q:ℝ) ≤ ((T:ℝ≥0):ℝ) := by simpa using hT
  refine ⟨T,dualTest f hf (q:ℝ),hT,fun s _ y => dual_atom f hf (q:ℝ) T s hqt y,
    dual_init f hf (q:ℝ) ν T hp.le hqt,?_⟩
  intro e Y hY
  exact dual_read f hf (q:ℝ) e Y hp.le (Measure.ae_ae_of_ae_prod (ae_mono (sub_strip hT) hY))


end SHEUnified.TriHeat
end
