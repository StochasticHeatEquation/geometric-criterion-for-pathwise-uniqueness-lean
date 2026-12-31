import L16LayerSignature
import TriHeatMarkedPaths

/-! Recover the increment using the second full marked process in the same
limit as the lower solution. The projection retains both random measures,
all counts and the joint future independence on the common filtration. -/
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.BoundaryFive
set_option synthInstance.maxSize 512
set_option maxRecDepth 2200
set_option maxHeartbeats 2200000
open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
open Unified.Stable SHEUnified.Group19
open scoped Range BoundedContinuousFunction
open SHEUnified.TriHeat
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {μ ν : FiniteMeasure ℝ} {u : Paths.Field Ω}
    {Z : Paths.Process Ω}

def MarkedJointLayer {δ : Stable.Index} {D : MarkedPRM δ P F}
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
          DriverKernel P F δ.val γ u Q (markedRead D) (markedRead B) (markedRead B') κ ∧
          Stable.LocalWeakSolution A' γ μ (Inclusion.process (lowerSide P Q) Z)
            (Inclusion.field (lowerSide P Q) u) ∧
          ∃ Y : Paths.Process (Sample Q),
            Paths.WeakData (prob Q) (jointF Q F) δ.val ν Y (difference Q) ∧
            ∀ f, Gaussian.IsTest f → Stable.LocalIdentity B' 1 ν Y
              (Triangle.source δ.val γ (Inclusion.field (lowerSide P Q) u) (difference Q)) f

theorem marked_joint_layer {δ : Stable.Index} {D : MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) (ν : FiniteMeasure ℝ) :
    MarkedJointLayer s ν := by
  obtain ⟨A,B,V,hA,hB,cA,cB,pair,sl,q,pa,c,φ,Q,hQ,A',B',l,p,ly,held,κ,pk,hk⟩ :=
    original_marked s ν
  have res := marked_rationalResidual sl.paths.predictable q φ
  obtain ⟨I,hi⟩ := stageMarks l.obs (admissible (markedParam s)) B
  obtain ⟨Y,hy,eq⟩ := marked_increment l.obs (admissible (markedParam s))
    (B:=B) (D:=B') (idx:=address) (δ:=ν) (fun _ => stable_record B) l.record₂ hi (res I hi)
  exact ⟨A,B,V,hA,hB,cA,cB,pair,sl,q,pa,c,φ,Q,hQ,A',B',l,p,ly,held,κ,pk,hk,l.lower,Y,hy,eq⟩

theorem marked_layer_given {δ : Stable.Index} {D : MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) (ν : FiniteMeasure ℝ) :
    LayerAt δ.val γ μ ν := by
  obtain ⟨A,B,V,hA,hB,cA,cB,pair,sl,q,pa,c,φ,Q,hQ,A',B',l,p,ly,held,κ,pk,hk,low,Y,hy,eq⟩ :=
    marked_joint_layer s ν
  exact ⟨Sample Q,inferInstance,prob Q,inferInstance,jointF Q F,inferInstance,inferInstance,
    Inclusion.process (lowerSide P Q) Z,Y,Inclusion.field (lowerSide P Q) u,difference Q,
    Or.inr ⟨δ,rfl,A',B',l.pair,low,hy,eq⟩⟩

end SHEUnified.BoundaryFive
end

#check @SHEUnified.BoundaryFive.MarkedJointLayer
#print axioms SHEUnified.BoundaryFive.MarkedJointLayer
#check @SHEUnified.BoundaryFive.marked_joint_layer
#print axioms SHEUnified.BoundaryFive.marked_joint_layer
#check @SHEUnified.BoundaryFive.marked_layer_given
#print axioms SHEUnified.BoundaryFive.marked_layer_given
