import DotBias6.SampleActual
import Unified.Local16.StrongCoefficient
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.SampleUpper
/-- Exact eligible-level overshoot input of the independently accepted
mass-change theorem, both Gaussian and marked stable, on the same actual
regularized pair and original normalized likelihood. -/
theorem actual_mass_eligible {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ d : ℝ} {L : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    (hX : SchemePath L B.scheme γ μ X u) (hY : SchemePath L B.scheme γ ν Y v)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ))
    (hd : 0<d) (he : (μ.mass:ℝ)-(ν.mass:ℝ)=d) :
    ∀ᵐ l : ℝ ∂volume, 0<l → DotBias6.Eligible (Bias.law P (ratio X Y d) 2) (ratio X Y d) 2 α l := by
  have hs : DotBias6.SameInput P F α γ μ ν X Y u v := by
    refine ⟨ho,?_⟩
    cases L with
    | white W => exact Or.inl ⟨rfl,W,B.scheme,hX,hY⟩
    | @marked δ D => exact Or.inr ⟨δ,rfl,D,B.ξ,B.pos,B.A,B.interval,B.bounded,B.full,hX,hY⟩
  exact (DotBias6.sampling_law hs hd he 2).2.2.2.2.2
end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.actual_mass_eligible

