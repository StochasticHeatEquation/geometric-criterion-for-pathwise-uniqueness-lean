import Unified.DotTakeover.Zoom18.OrdinaryImports
import G19GapMoments
import Unified.DotTakeover.Survival.G19DifferenceOriginal
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab SHEUnified.TriHeat Unified.Local16
open Unified.Local17.Physical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {μ ν : FiniteMeasure ℝ} {u : Paths.Field Ω} {Z : Paths.Process Ω}
    {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]
    {φ : ℕ → ℕ}

open SHEUnified.Group19 Unified.Resolve Unified.Shift
variable {a : Stable.Index} {U : Paths.Process Ω} {z : Paths.Field Ω} {i : Option Stable.Index}

/-- The original difference-survival predicate observes the same increment,
with no change of the initial law, field, filtration or drivers. -/
theorem gap_actual (r : Realized i γ P F μ ν U Z u z) :
    OriginalGap P F ν Z (orderedAlpha i) γ := by
  cases i with
  | none =>
    obtain ⟨W,B,A,h⟩ := r
    exact ⟨μ,U+Z,U,u+z,u,z,ae_of_all _ fun _ _ => rfl,h.paths.predictable,h.paths.leftDensity,
      Or.inl ⟨rfl,A,W,B,h.upper,h.lower,h.pair.1,h.increment⟩⟩
  | some a =>
    obtain ⟨D,B,A,h⟩ := r
    exact ⟨μ,U+Z,U,u+z,u,z,ae_of_all _ fun _ _ => rfl,h.paths.predictable,h.paths.leftDensity,
      Or.inr ⟨a,rfl,A,D,B,h.upper,h.lower,h.pair.1,h.increment⟩⟩

theorem original_gap_with_pair (i : Option Stable.Index)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (μ ν : FiniteMeasure ℝ) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (U Z : Paths.Process Ω) (u z : Paths.Field Ω),
      Realized i γ P F μ ν U Z u z ∧ OriginalGap P F ν Z (orderedAlpha i) γ := by
  obtain ⟨c⟩ := ordered_survival_coupling i hg μ ν
  letI := c.m
  letI := c.pr
  letI := c.ic
  letI := c.rc
  exact ⟨c.Ω,c.m,c.P,c.pr,c.F,c.ic,c.rc,c.U,c.V,c.u,c.v,c.actual,gap_actual c.actual⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.gap_actual
#print axioms SHEUnified.Group19.Triangle.gap_actual
#check @SHEUnified.Group19.Triangle.original_gap_with_pair
#print axioms SHEUnified.Group19.Triangle.original_gap_with_pair

