import TriHeatPaired
import TriHeatPaper

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {a : ℝ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
open Unified.Stable SHEUnified.Group19
open scoped Range

/-- The given lower process is a power solution in the original sense. -/
def OriginalSolution (d : Driver P F a) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (Z : Paths.Process Ω) (u : Paths.Field Ω) : Prop :=
  match d with
  | .white W => Gaussian.WeakSolution W γ μ Z u
  | .marked D => Stable.LocalWeakSolution D γ μ Z u

/-- The two drivers are the two physical projections. The same witnesses
occur in the law of both records, in the limit and in the product equation. -/
def PhysicalProduct (d : Driver P F a) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (Z : Paths.Process Ω) (u : Paths.Field Ω) (V : ℕ → Paths.Field (Twice P))
    (Q : Measure (Twice P × Space)) [IsProbabilityMeasure Q] (φ : ℕ → ℕ) :
    Driver (twice P) (productF P F) a → Driver (twice P) (productF P F) a → Prop :=
  match d with
  | .white W => fun A B =>
      ∃ (X Y : WhiteNoise (twice P) (productF P F))
        (X' Y' : WhiteNoise (prob Q) (jointF Q F)),
        A = .white X ∧ B = .white Y ∧
        (∀ C, X.value C = W.value C ∘ Triangle.first P) ∧
        (∀ C, Y.value C = W.value C ∘ Triangle.second P) ∧ whitePair X Y ∧
        WhiteLimit X Y γ μ (Inclusion.process (Triangle.first P) Z)
          (Inclusion.field (Triangle.first P) u) V Q φ X' Y' ∧
        FullLaw (twice P) (Inclusion.field (Triangle.first P) u) V φ Q
          (fun ω => (whiteRead X ω,whiteRead Y ω)) (fun z => (whiteRead X' z,whiteRead Y' z))
  | @Driver.marked _ _ _ _ _ δ D => fun A B =>
      ∃ (X Y : MarkedPRM δ (twice P) (productF P F))
        (X' Y' : MarkedPRM δ (prob Q) (jointF Q F)),
        A = .marked X ∧ B = .marked Y ∧
        X.N = D.N ∘ Triangle.first P ∧ Y.N = D.N ∘ Triangle.second P ∧
        (∀ C, X.count C = D.count C ∘ Triangle.first P) ∧
        (∀ C, Y.count C = D.count C ∘ Triangle.second P) ∧ markedPair X Y ∧
        MarkedLimit X Y γ μ (Inclusion.process (Triangle.first P) Z)
          (Inclusion.field (Triangle.first P) u) V Q φ X' Y' ∧
        FullLaw (twice P) (Inclusion.field (Triangle.first P) u) V φ Q
          (fun ω => (markedRead X ω,markedRead Y ω)) (fun z => (markedRead X' z,markedRead Y' z))


end SHEUnified.TriHeat
end
