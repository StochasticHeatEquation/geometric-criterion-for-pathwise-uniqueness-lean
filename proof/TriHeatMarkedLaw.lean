import TriHeatFullObservation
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

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]
    {R : Twice P → Δ} {κ : Kernel Ω (Space × Δ)} [IsMarkovKernel κ]

/-- No comparison, residual or auxiliary kernel inputs occur in the goal. -/
def MarkedComplete {δ : Stable.Index} {D : MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) (ν : FiniteMeasure ℝ) : Prop :=
    ∃ (A B : MarkedPRM δ (twice P) (productF P F)) (V : ℕ → Paths.Field (Twice P)),
      A.N = D.N ∘ Triangle.first P ∧ B.N = D.N ∘ Triangle.second P ∧
      (∀ C, A.count C = D.count C ∘ Triangle.first P) ∧
      (∀ C, B.count C = D.count C ∘ Triangle.second P) ∧ markedPair A B ∧
      Stable.LocalWeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
        (Inclusion.field (Triangle.first P) u) ∧
      Approx (.marked B) (markedParam s) ν (Inclusion.field (Triangle.first P) u) V ∧
      Paper (.marked B) γ ν (Inclusion.field (Triangle.first P) u) (numbered V) ∧
      Conclusion (twice P) ν V ∧
      ∃ (φ : ℕ → ℕ) (Q : Measure (Twice P × Space)) (_ : IsProbabilityMeasure Q)
        (A' B' : MarkedPRM δ (prob Q) (history Q (productF P F))),
        MarkedLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
          (Inclusion.field (Triangle.first P) u) V Q φ A' B' ∧
        FullLaw (twice P) (Inclusion.field (Triangle.first P) u) V φ Q
          (fun ω => (markedRead A ω,markedRead B ω)) (fun z => (markedRead A' z,markedRead B' z)) ∧
        Layers P F δ.val γ μ Z u Q ∧
        (∃ E : MarkedPRM δ (prob Q) (wideF Q F),
          E.N = B'.N ∧ StableRecord E address (Limit.stable B ∘ old Q)) ∧
        ∃ (κ : Kernel Ω (Space × MarkData)) (_ : IsMarkovKernel κ),
          DriverKernel P F δ.val γ u Q (markedRead D) (markedRead B) (markedRead B') κ

/-- The only open input here is positivity on the actual second copy. -/
theorem marked_paired_scope {δ : Stable.Index} {D : MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) (ν : FiniteMeasure ℝ)
    (cmp : ∀ B : MarkedPRM δ (twice P) (productF P F),
      B.N = D.N ∘ Triangle.second P → JumpSign B) :
    MarkedComplete s ν := by
  obtain ⟨A,B,hA,hB,cA,cB,pair⟩ := marked_copy D
  have sl := retained_marked (first_retains P F) hA s
  obtain ⟨V,q⟩ := finite_jump B (markedParam sl) ν
    (Group02.RegDensity.pred (marked_lower sl)) (cmp B hB)
  obtain ⟨c,φ,Q,hQ,A',B',l,p⟩ := marked_paired sl pair q
  obtain ⟨r,f⟩ := l.frozen s sl hB q
  obtain ⟨κ,pk,hk⟩ := l.kernel s sl hB q
  refine ⟨A,B,V,hA,hB,cA,cB,pair,sl,q,q.paper c,c,φ,Q,hQ,A',B',l,p,r,f,κ,pk,?_⟩
  exact hk.driver l.joint (markedRead_meas D) (markedRead_meas B) (markedRead_meas B')
    (marked_read_copy (second_retains P F) hB cB)
    (marked_read_copy (retain (productF P F) l.joint.old_law) l.second l.count₂)


end SHEUnified.TriHeat
end
