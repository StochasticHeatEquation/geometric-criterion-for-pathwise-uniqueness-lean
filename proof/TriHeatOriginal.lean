import TriHeatPrototype
import TriHeatOriginalWhite
import TriHeatOriginalMarked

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
    {a γ : ℝ} {μ : FiniteMeasure ℝ} {u : Paths.Field Ω}
    {Z : Paths.Process Ω} {d : ClockRoot.Driver P F a}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open Unified.Stable SHEUnified.Group19
open scoped Range

/-- Triangular heat approximation on the usual completed product.
All parameters and both drivers are those of the given power solution.
The same subsequence witnesses the limit of the paths and both records. -/
theorem triangular_heat_approximation
    (s : OriginalSolution d γ μ Z u) (ν : FiniteMeasure ℝ) :
    ∃ (A B : Driver (twice P) (productF P F) a)
      (V : ℕ → Paths.Field (Twice P)),
      OriginalSolution A γ μ (Inclusion.process (Triangle.first P) Z)
        (Inclusion.field (Triangle.first P) u) ∧
      Paper B γ ν (Inclusion.field (Triangle.first P) u) (numbered V) ∧
      Conclusion (twice P) ν V ∧
      ∃ (φ : ℕ → ℕ) (Q : Measure (Twice P × Space)) (_ : IsProbabilityMeasure Q),
        StrictMono φ ∧ PhysicalProduct d γ μ Z u V Q φ A B ∧ Layers P F a γ μ Z u Q := by
  cases d with
  | white W =>
    obtain ⟨A,B,V,hA,hB,pair,sl,_,pa,c,φ,Q,hQ,A',B',l,p,r,_⟩ :=
      original_white (W:=W) (γ:=γ) (μ:=μ) (Z:=Z) (u:=u) s ν
    exact ⟨.white A,.white B,V,sl,pa,c,φ,Q,hQ,l.joint.strict,
      ⟨A,B,A',B',rfl,rfl,hA,hB,pair,l,p⟩,r⟩
  | marked D =>
    obtain ⟨A,B,V,hA,hB,cA,cB,pair,sl,_,pa,c,φ,Q,hQ,A',B',l,p,r,_⟩ :=
      original_marked (D:=D) (γ:=γ) (μ:=μ) (Z:=Z) (u:=u) s ν
    exact ⟨.marked A,.marked B,V,sl,pa,c,φ,Q,hQ,l.joint.strict,
      ⟨A,B,A',B',rfl,rfl,hA,hB,cA,cB,pair,l,p⟩,r⟩


end SHEUnified.TriHeat
end
