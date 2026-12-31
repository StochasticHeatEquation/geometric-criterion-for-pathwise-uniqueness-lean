import TriHeatLayers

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

/-- The second copy is selected on the completion of the actual product and
the usual augmentation of the product filtration. No driver or joint law is
assumed on the enlarged space. -/
theorem frozen_triangular_heat_white {W : WhiteNoise P F}
    (s : Gaussian.WeakSolution W γ μ Z u) (ν : FiniteMeasure ℝ)
    (cmp : ∀ B : WhiteNoise (twice P) (productF P F),
      (∀ C, B.value C = W.value C ∘ Triangle.second P) → LinearPositive (.white B)) :
    ∃ (A B : WhiteNoise (twice P) (productF P F)) (V : ℕ → Paths.Field (Twice P)),
      (∀ C, A.value C = W.value C ∘ Triangle.first P) ∧
      (∀ C, B.value C = W.value C ∘ Triangle.second P) ∧ whitePair A B ∧
      Gaussian.WeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
        (Inclusion.field (Triangle.first P) u) ∧
      Approx (.white B) (whiteParam s) ν (Inclusion.field (Triangle.first P) u) V ∧
      Conclusion (twice P) ν V ∧
      ∃ (φ : ℕ → ℕ) (Q : Measure (Twice P × Space)) (_ : IsProbabilityMeasure Q)
        (A' B' : WhiteNoise (prob Q) (history Q (productF P F))),
        WhiteLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
          (Inclusion.field (Triangle.first P) u) V Q φ A' B' ∧
        Layers P F 2 γ μ Z u Q ∧ ∃ D : WhiteNoise (prob Q) (wideF Q F),
          (∀ C, D.value C = B'.value C) ∧ WhiteRecord D address (Limit.white B ∘ old Q) := by
  obtain ⟨A,B,V,hA,hB,pair,sl,hV,conc,φ,Q,hQ,A',B',l⟩ :=
    triangular_heat_approximation_white s ν cmp
  exact ⟨A,B,V,hA,hB,pair,sl,hV,conc,φ,Q,hQ,A',B',l,l.frozen s sl hB hV⟩

/-- Includes both entire point measures and every count. The finite stages
use the all-mark normalized integral, after patching the actual capped equations. -/
theorem frozen_triangular_heat_marked {δ : Stable.Index} {D : MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) (ν : FiniteMeasure ℝ)
    (cmp : ∀ B : MarkedPRM δ (twice P) (productF P F),
      B.N = D.N ∘ Triangle.second P → LinearPositive (.marked B)) :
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
        Layers P F δ.val γ μ Z u Q ∧ ∃ E : MarkedPRM δ (prob Q) (wideF Q F),
          E.N = B'.N ∧ StableRecord E address (Limit.stable B ∘ old Q) := by
  obtain ⟨A,B,V,hA,hB,cA,cB,pair,sl,hV,conc,φ,Q,hQ,A',B',l⟩ :=
    triangular_heat_approximation_marked s ν cmp
  exact ⟨A,B,V,hA,hB,cA,cB,pair,sl,hV,conc,φ,Q,hQ,A',B',l,l.frozen s sl hB hV⟩

end SHEUnified.TriHeat
end
