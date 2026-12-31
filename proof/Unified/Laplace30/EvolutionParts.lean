import Unified.Laplace30.RowKernel
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {g : ℝ →ᵇ ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {b : Strong.Fixed a.val} {μ : State} {Z : Paths.Process Ω} {v : Paths.Field Ω}
local instance : BorelSpace State := Theory15.stateBorel

variable {S : Strip} {H : ℝ≥0} {k n : ℕ}

open Theory13 (ext0 action exponent)
open Theory13.DC30 (Law Moment forwardSize)
open DualOrder (domain mesh activity)
open Unified.Laplace30.DualOrder.Lattice (cone)

/-- Share the same actual cell processes when supplying the two finite
identities and the grid side of the cutoff coupling. -/
structure SiteFacts (P : Measure Ω) (B : Strong.Fixed α) (γ : ℝ) (H : ℝ≥0)
    (Y : DualOrder.GridFamily Ω) : Prop where
  law : ∀ n, ∀ x ∈ cone (domain n), Law P (domain n) H (Y n x)
  initial : ∀ n, ∀ x ∈ cone (domain n), ∀ᵐ ω ∂P, Y n x 0 ω = ext0 (domain n) x
  moment : ∀ n, ∀ x ∈ cone (domain n),
    Moment P H (Y n x) (forwardSize (domain n) (mesh n) B.ξ γ α)

def FrozenForward (P : Measure Ω) (B : Strong.Fixed α) (γ : ℝ) (H : ℝ≥0)
    (Y : DualOrder.GridFamily Ω) : Prop :=
  ∀ n, ∀ x ∈ cone (domain n), ∀ w ∈ cone (domain n), ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
    (∫ u in Ioc s t, ∫ ω, action (domain n) (mesh n) α (activity B.A n)
       (exponent B.ξ γ α) (Y n x u ω) w ∂P) =
      (∫ ω, Theory13.laplace (domain n) (mesh n) (Y n x t ω) w ∂P) -
        ∫ ω, Theory13.laplace (domain n) (mesh n) (Y n x s ω) w ∂P

omit [IsProbabilityMeasure P] in
theorem evolution (z : SiteFacts P B γ H Y) (h : FrozenForward P B γ H Y) :
    DualOrder.GridEvolution P B γ H Y :=
  fun n => ⟨z.law n,z.initial n,z.moment n,h n⟩

end Unified.Laplace30.MarkedGrid
