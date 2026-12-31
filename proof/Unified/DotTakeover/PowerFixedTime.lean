import Actual.Fixed
import Actual.Weak
import Unified.Theory14.WeakBoundaryHitScaling
import Unified.Theory15.WeakBoundaryBoxes
import Mathlib.Topology.Order.LeftRightLim

open MeasureTheory ProbabilityTheory Filter SheTheorem Unified
open scoped NNReal Topology

namespace Dot03FixedTime
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Local17.Physical.Law} {α γ T : ℝ}

/-- Supply the left read required by hitFromState and the manuscript equality
on one event for the chosen deterministic T, including a zero initial measure. -/
theorem boundary_read (sol : Theory14.BoundarySolution P F K α γ μ X u)
    (ht : 0 < T) :
    ∀ᵐ ω ∂P, Tendsto (fun s => X s ω) (𝓝[<] T.toNNReal) (𝓝 (X T.toNNReal ω)) ∧
      X T.toNNReal ω = Function.leftLim (fun s => X s ω) T.toNNReal := by
  have ht' : 0 < T.toNNReal := Real.toNNReal_pos.mpr ht
  haveI := nhdsLT_neBot_of_exists_lt ⟨0, ht'⟩
  have hlim : ∀ᵐ ω ∂P,
      Tendsto (fun s => X s ω) (𝓝[<] T.toNNReal) (𝓝 (X T.toNNReal ω)) := by
    by_cases hm : μ = 0
    · rcases sol with ⟨W,h,_,_⟩ | ⟨d,N,h,_,_⟩
      · exact (h.paths.gaussian rfl).mono fun _ hw => hw.continuousWithinAt
      · exact SHEClosed.Actual.stable_left h ht'
    · exact (Theory14.BoundarySolution.data sol hm ht).2.2
  exact hlim.mono fun _ hw => ⟨hw, (leftLim_eq_of_tendsto hw).symm⟩

/-- The two boundary interfaces have identical witnesses and kernel indices. -/
theorem boundary_power_read (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) :
    ∀ᵐ ω ∂P, Tendsto (fun s => X s ω) (𝓝[<] T.toNNReal) (𝓝 (X T.toNNReal ω)) ∧
      X T.toNNReal ω = Function.leftLim (fun s => X s ω) T.toNNReal :=
  boundary_read (P := P) (F := F) (K := K) (α := α) (γ := γ)
    (μ := μ) (X := X) (u := u) sol ht

/-- No supplied kernel, spectral estimate, initial positivity or version of
the density is required from the caller. -/
theorem power_no_fixed_jump (ht : 0 < T) :
    (∀ W : WhiteNoise P F, Gaussian.WeakSolution W γ μ X u →
      ∀ᵐ ω ∂P, X T.toNNReal ω = Function.leftLim (fun s => X s ω) T.toNNReal) ∧
    (∀ (d : Stable.Index) (N : Stable.MarkedPRM d P F),
      Stable.LocalWeakSolution N γ μ X u →
      ∀ᵐ ω ∂P, X T.toNNReal ω = Function.leftLim (fun s => X s ω) T.toNNReal) := by
  constructor
  · intro W h
    have sol : Theory15.BoundaryPower P F μ X u (Shift.whiteKernel.{v} h.admissible) 2 γ :=
      Or.inl ⟨W,h,rfl,rfl⟩
    exact (boundary_power_read sol ht).mono fun _ hw => hw.2
  · intro d N h
    have sol : Theory15.BoundaryPower P F μ X u
        (Shift.jumpKernel.{v} (b := d) h.admissible) d.val γ :=
      Or.inr ⟨d,N,h,rfl,rfl⟩
    exact (boundary_power_read sol ht).mono fun _ hw => hw.2

end Dot03FixedTime

#check @SHEClosed.Actual.stable_left
#check @Unified.Paths.WeakData.gaussian
#check @Unified.Theory14.BoundarySolution.data
#check @Dot03FixedTime.power_no_fixed_jump
#print axioms SHEClosed.Actual.stable_left_test
#print axioms SHEClosed.Actual.stable_left
#print axioms Unified.Theory14.BoundarySolution.data
#print axioms Dot03FixedTime.boundary_read
#print axioms Dot03FixedTime.boundary_power_read
#print axioms Dot03FixedTime.power_no_fixed_jump
