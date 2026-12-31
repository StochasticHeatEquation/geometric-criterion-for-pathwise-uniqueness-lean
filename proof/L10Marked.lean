import TriHeatMain
import L10JumpSign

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

/-- Includes both entire point measures and every count. The finite stages
use the all-mark normalized integral, after patching the actual capped equations. -/
theorem triangular_heat_marked_unconditional {δ : Stable.Index} {D : MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) (ν : FiniteMeasure ℝ) :
    ∃ (A B : MarkedPRM δ (twice P) (productF P F)) (V : ℕ → Paths.Field (Twice P)),
      A.N = D.N ∘ Triangle.first P ∧ B.N = D.N ∘ Triangle.second P ∧
      (∀ C, A.count C = D.count C ∘ Triangle.first P) ∧
      (∀ C, B.count C = D.count C ∘ Triangle.second P) ∧ markedPair A B ∧
      Stable.LocalWeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
        (Inclusion.field (Triangle.first P) u) ∧
      Approx (.marked B) (markedParam s) ν (Inclusion.field (Triangle.first P) u) V ∧
      Conclusion (twice P) ν V ∧
      ∃ (φ : ℕ → ℕ) (Q : Measure (Twice P × Space)) (_ : IsProbabilityMeasure Q)
        (A' B' : MarkedPRM δ (prob Q) (history Q (productF P F))),
        MarkedLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
          (Inclusion.field (Triangle.first P) u) V Q φ A' B' ∧
        Layers P F δ.val γ μ Z u Q ∧
        (∃ E : MarkedPRM δ (prob Q) (wideF Q F),
          E.N = B'.N ∧ StableRecord E address (Limit.stable B ∘ old Q)) ∧
        ∃ (κ : Kernel Ω (Space × MarkData)) (_ : IsMarkovKernel κ),
          CausalLimit P F δ.val γ u Q (markedRead B) κ := by
  exact finite_triangular_heat_marked s ν (fun B _ => jump_sign B)

end SHEUnified.TriHeat
end
