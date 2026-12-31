import G19JointOrdered
import TriHeatOriginalWhite
import TriHeatOriginalMarked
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

open SHEUnified.Group19

/-- Given any actual lower solution, the joint history supports its pullback,
the increment with an independent driver, and the sum driven by their rotation.
The kernel statement retains the conditional law of the full second driver. -/
theorem white_extend_actual {W : WhiteNoise P F}
    (s : Gaussian.WeakSolution W γ μ Z u) (ν : FiniteMeasure ℝ) :
    ∃ (Q : Measure (Twice P × Space)) (_ : IsProbabilityMeasure Q)
      (A B C : WhiteNoise (prob Q) (history Q (productF P F)))
      (Y : Paths.Process (Twice P × Space)),
      (∀ D, A.value D = W.value D ∘ lowerSide P Q) ∧
      (∀ D, B.value D = W.value D ∘ (Triangle.second P ∘ old Q)) ∧
      Layers P F 2 γ μ Z u Q ∧
      (∃ (κ : Kernel Ω (Space × WhiteData)) (_ : IsMarkovKernel κ),
        DriverKernel P F 2 γ u Q (whiteRead W) (whiteRead W ∘ Triangle.second P)
          (whiteRead B) κ) ∧
      WhiteRotation A B C (leftWeight 2 γ (Inclusion.field (lowerSide P Q) u) (difference Q))
        (rightWeight 2 γ (Inclusion.field (lowerSide P Q) u) (difference Q)) ∧
      WhiteOutput A B C γ μ ν (Inclusion.process (lowerSide P Q) Z) Y
        (Inclusion.field (lowerSide P Q) u) (difference Q) := by
  obtain ⟨A,B,V,hA,hB,pair,sl,q,pa,c,φ,Q,hQ,A',B',r,p,layers,_,κ,pk,hk⟩ :=
    original_white s ν
  obtain ⟨Y,C,rot,out⟩ := white_on_history r q
  refine ⟨Q,hQ,A',B',C,Y,?_,?_,layers,⟨κ,pk,?_⟩,rot,out⟩
  · intro D
    rw [r.first,hA]
    rfl
  · intro D
    rw [r.second,hB]
    rfl
  · have e : whiteRead B = whiteRead W ∘ Triangle.second P := white_read_copy hB
    rw [← e]
    exact hk

/-- Analogous extension retaining the original random measures on every mark,
their joint filtration and the precise scaling producing the upper driver. -/
theorem marked_extend_actual {a : Stable.Index} {D : MarkedPRM a P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) (ν : FiniteMeasure ℝ) :
    ∃ (Q : Measure (Twice P × Space)) (_ : IsProbabilityMeasure Q)
      (A B C : MarkedPRM a (prob Q) (history Q (productF P F)))
      (Y : Paths.Process (Twice P × Space)),
      A.N = D.N ∘ lowerSide P Q ∧
      B.N = D.N ∘ (Triangle.second P ∘ old Q) ∧
      Layers P F a.val γ μ Z u Q ∧
      (∃ (E : MarkedPRM a (twice P) (productF P F))
          (κ : Kernel Ω (Space × MarkData)) (_ : IsMarkovKernel κ),
        E.N = D.N ∘ Triangle.second P ∧ markedRead E =ᵐ[twice P] markedRead D ∘ Triangle.second P ∧
        DriverKernel P F a.val γ u Q (markedRead D) (markedRead E)
          (markedRead B) κ) ∧
      C.N = scaledSum A B
        (leftWeight a.val γ (Inclusion.field (lowerSide P Q) u) (difference Q))
        (rightWeight a.val γ (Inclusion.field (lowerSide P Q) u) (difference Q)) ∧
      MarkedOutput A B C γ μ ν (Inclusion.process (lowerSide P Q) Z) Y
        (Inclusion.field (lowerSide P Q) u) (difference Q) := by
  obtain ⟨A,B,V,hA,hB,cA,cB,pair,sl,q,pa,c,φ,Q,hQ,A',B',r,p,layers,_,κ,pk,hk⟩ :=
    original_marked s ν
  obtain ⟨Y,C,rot,out⟩ := marked_on_history r q
  refine ⟨Q,hQ,A',B',C,Y,?_,?_,layers,⟨B,κ,pk,hB,
    marked_read_copy (second_retains P F) hB cB,hk⟩,rot,out⟩
  · rw [r.first,hA]
    rfl
  · rw [r.second,hB]
    rfl


end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.white_extend_actual
#print axioms SHEUnified.Group19.Triangle.white_extend_actual
#check @SHEUnified.Group19.Triangle.marked_extend_actual
#print axioms SHEUnified.Group19.Triangle.marked_extend_actual

