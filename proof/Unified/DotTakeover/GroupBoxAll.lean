import Unified.DotTakeover.GroupBoxDensity

/- Index the family by every realization in any given universe.
   These records contain precisely the unscaled data. -/
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxTight

open Unified.Local17.Physical (FM)
open SHEClosed.Joint (scaling)
universe v
variable {L γ : ℝ} {T : ℝ≥0} {α : Stable.Index}

structure GaussianCase (γ L : ℝ) where
  Ω : Type v
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 m
  [rc : F.IsRightContinuous]
  [complete : F.IsComplete P]
  W : WhiteNoise P F
  μ : FM
  X : Paths.Process Ω
  u : Paths.Field Ω
  start : μ ∈ K L
  sol : Gaussian.WeakSolution W γ μ X u

def GaussianCase.law (ht : 0 < T) (i : GaussianCase.{v} γ L) :
    Measure (LocalL1 × ℝ≥0) :=
  letI := i.m
  i.P.map (output i.X ht (1-T) (scaling 2 γ))

theorem gaussian_all (hL : 0 < L) (ht : 0 < T) (ht' : T < 1) :
    IsTightMeasureSet (Set.range fun i : GaussianCase.{v} γ L => GaussianCase.law ht i) := by
  let (i : GaussianCase.{v} γ L) : MeasurableSpace i.Ω := i.m
  let (i : GaussianCase.{v} γ L) : IsProbabilityMeasure i.P := i.prob
  let (i : GaussianCase.{v} γ L) : i.F.IsRightContinuous := i.rc
  let (i : GaussianCase.{v} γ L) : i.F.IsComplete i.P := i.complete
  exact (gaussian_box_density_tightness (J := GaussianCase.{v} γ L) (Ω := fun i => i.Ω)
    (m := fun i => i.m) (P := fun i => i.P) (F := fun i => i.F)
    (W := fun i => i.W) (X := fun i => i.X) (u := fun i => i.u)
    (μ := fun i => i.μ) (γ := γ) (fun i => i.sol) hL (fun i => i.start) ht ht').law

structure StableCase (α : Stable.Index) (γ L : ℝ) where
  Ω : Type v
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 m
  [rc : F.IsRightContinuous]
  [complete : F.IsComplete P]
  D : Stable.MarkedPRM α P F
  μ : FM
  X : Paths.Process Ω
  u : Paths.Field Ω
  start : μ ∈ K L
  sol : Stable.LocalWeakSolution D γ μ X u

def StableCase.law (ht : 0 < T) (i : StableCase.{v} α γ L) :
    Measure (LocalL1 × ℝ≥0) :=
  letI := i.m
  i.P.map (output i.X ht (1-T) (scaling α.val γ))

theorem stable_all (hL : 0 < L) (ht : 0 < T) (ht' : T < 1) :
    IsTightMeasureSet (Set.range fun i : StableCase.{v} α γ L => StableCase.law ht i) := by
  let (i : StableCase.{v} α γ L) : MeasurableSpace i.Ω := i.m
  let (i : StableCase.{v} α γ L) : IsProbabilityMeasure i.P := i.prob
  let (i : StableCase.{v} α γ L) : i.F.IsRightContinuous := i.rc
  let (i : StableCase.{v} α γ L) : i.F.IsComplete i.P := i.complete
  exact (stable_box_density_tightness (J := StableCase.{v} α γ L) (Ω := fun i => i.Ω)
    (m := fun i => i.m) (P := fun i => i.P) (F := fun i => i.F)
    (D := fun i => i.D) (α := α) (X := fun i => i.X) (u := fun i => i.u)
    (μ := fun i => i.μ) (γ := γ) (fun i => i.sol) hL (fun i => i.start) ht ht').law

end SHEClosed.Actual.BoxTight
#print axioms SHEClosed.Actual.BoxTight.gaussian_all
#print axioms SHEClosed.Actual.BoxTight.stable_all
