import L14Increment.GapPrice
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 900
set_option maxHeartbeats 160000

namespace Passage

open SHEClosed.Weighted L14Amplitude Group12.Increment


theorem gap_right (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    {X U Z : Paths.Process Ω}
    (hx : Paths.WeakData P F (orderedAlpha i) (ν+δ) X x)
    (hu : Paths.WeakData P F (orderedAlpha i) ν U u)
    (split : ∀ᵐ ω ∂P, ∀ t, X t ω = U t ω + Z t ω)
    (lx : LocalField P x) (lu : LocalField P u)
    (le : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), u t.toNNReal ω ≤ᵐ[volume] x t.toNNReal ω)
    (f : Resolve.Probe) (r : ℝ) :
    ∀ᵐ ω ∂P, IsRightContinuous (fun t =>
      weight Z x u (orderedAlpha i) (orderedAlpha i*γ) f r t ω) := by
  filter_upwards [gap_price i hg hx.predictable hu.predictable lx lu le f r,
    hx.cadlag,hu.cadlag,split] with ω hi cx cu sp
  have hc := (primitive hi).neg.rexp.isCadlag.isRightContinuous
  have hh := (flow_right f r cx cu sp).mul hc
  simp only [Pi.mul_def] at hh
  exact hh

end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.gap_right
