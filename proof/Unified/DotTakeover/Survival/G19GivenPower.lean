import Unified.DotTakeover.Survival.G19DiffRead
import Actual.FullSolution

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17.Physical Unified.Theory03.Forward
open scoped NNReal ENNReal Topology Pointwise

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω} {α γ : ℝ}

/-- Input on the given basis. A law kernel is not part of the hypothesis.
Both clauses use the original process and permit the zero start. -/
def GivenPower (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsComplete P] [F.IsRightContinuous] (μ : FM) (X : Paths.Process Ω) (α γ : ℝ) : Prop :=
  (α = 2 ∧ ∃ (W : WhiteNoise P F) (u : Paths.Field Ω), Gaussian.WeakSolution W γ μ X u) ∨
  (∃ a : Stable.Index, α = a.val ∧ ∃ (D : Stable.MarkedPRM a P F) (u : Paths.Field Ω),
    Stable.LocalWeakSolution D γ μ X u)

theorem GivenPower.of_gaussian {W : WhiteNoise P F} (s : Gaussian.Solution W γ μ X u) :
    GivenPower P F μ X 2 γ :=
  Or.inl ⟨rfl,W,u,s.weakSolution⟩

theorem GivenPower.of_marked {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (s : Stable.LocalSolution D γ μ X u) : GivenPower P F μ X a.val γ :=
  Or.inr ⟨a,rfl,D,u,s.weakSolution⟩

theorem GivenPower.of_weak_marked {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (s : Stable.WeakSolution D γ μ X u) : GivenPower P F μ X a.val γ :=
  Or.inr ⟨a,rfl,D,u,Local17.Zoom.Jump.local_of_weak s⟩

/-- Introducing the law argument for the downstream lemmas is reversible. -/
theorem givenPower_iff :
    GivenPower P F μ X α γ ↔
      ∃ (u : Paths.Field Ω) (K : Law), Theory15.BoundaryPower P F μ X u K α γ := by
  constructor
  · rintro (⟨rfl,W,z,s⟩ | ⟨a,rfl,D,z,s⟩)
    · exact ⟨z,Shift.whiteKernel.{v} s.admissible,Or.inl ⟨W,s,rfl,rfl⟩⟩
    exact ⟨z,Shift.jumpKernel.{v} (b := a) s.admissible,Or.inr ⟨a,D,s,rfl,rfl⟩⟩
  rintro ⟨z,K,h⟩
  rcases h with ⟨W,s,e,_⟩ | ⟨a,D,s,e,_⟩
  · exact Or.inl ⟨e,W,z,s⟩
  exact Or.inr ⟨a,e,D,z,s⟩

theorem GivenPower.readings (s : GivenPower P F μ X α γ) :
    ReadPaths P F X μ := by
  obtain ⟨z,K,h⟩ := givenPower_iff.mp s
  exact power_paths h

/-- Pairwise distances include open endpoints, half-open intervals and
singletons. For the empty interval this width condition is vacuous. -/
theorem width_iff {J : Set ℝ} {t : ℝ} :
    shortWidth J t ↔ ∀ x ∈ J, ∀ y ∈ J, |x-y| ≤ Real.sqrt t := by
  constructor
  · intro h x hx y hy
    exact abs_le.mpr ⟨by linarith [h x hx y hy],h y hy x hx⟩
  intro h x hx y hy
  exact (le_abs_self (y-x)).trans (h y hy x hx)

end SHEUnified.Group19
end

#check @SHEUnified.Group19.GivenPower
#print axioms SHEUnified.Group19.GivenPower
#check @SHEUnified.Group19.GivenPower.of_gaussian
#print axioms SHEUnified.Group19.GivenPower.of_gaussian
#check @SHEUnified.Group19.GivenPower.of_marked
#print axioms SHEUnified.Group19.GivenPower.of_marked
#check @SHEUnified.Group19.GivenPower.of_weak_marked
#print axioms SHEUnified.Group19.GivenPower.of_weak_marked
#check @SHEUnified.Group19.givenPower_iff
#print axioms SHEUnified.Group19.givenPower_iff
#check @SHEUnified.Group19.GivenPower.readings
#print axioms SHEUnified.Group19.GivenPower.readings
#check @SHEUnified.Group19.width_iff
#print axioms SHEUnified.Group19.width_iff
