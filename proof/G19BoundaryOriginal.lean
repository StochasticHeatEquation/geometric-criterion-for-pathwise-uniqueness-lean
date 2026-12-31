import G19OriginalGap
import Unified.Theory15.WeakPastDetectionOriginal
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

theorem boundary_original_actual (i : Option Stable.Index)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) : boundaryOriginalPairs i γ := by
  intro μ ν _ _
  obtain ⟨Ω,m,P,pr,F,ic,rc,U,Z,u,z,r,_⟩ := original_gap_with_pair i hg μ ν
  cases i with
  | none =>
    obtain ⟨W,B,A,h⟩ := r
    exact ⟨Ω,m,P,pr,F,ic,rc,U+Z,U,Z,u+z,u,z,ae_of_all _ fun _ _ => rfl,h.paths.predictable,
      h.paths.leftDensity,A,W,B,h.upper,h.lower,h.pair.1,h.increment⟩
  | some a =>
    obtain ⟨D,B,A,h⟩ := r
    exact ⟨Ω,m,P,pr,F,ic,rc,U+Z,U,Z,u+z,u,z,ae_of_all _ fun _ _ => rfl,h.paths.predictable,
      h.paths.leftDensity,A,D,B,h.upper,h.lower,h.pair.1,h.increment⟩

open Unified.Theory15

theorem ordered_kernel_survival (i : Option Stable.Index)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival (orderedKernel.{w} i hg) (powerIndex (orderedAlpha i) γ) b :=
  boundary_local_survival hg hb
    (boundary_windows_from_increments hg (boundary_original_pairs_apply
      (boundary_original_actual i hg)) hb)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.boundary_original_actual
#print axioms SHEUnified.Group19.Triangle.boundary_original_actual

#check @SHEUnified.Group19.Triangle.ordered_kernel_survival
#print axioms SHEUnified.Group19.Triangle.ordered_kernel_survival

