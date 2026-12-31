import L16LayerSignature
import TriHeatWhitePaths

/-! Keep the original product, both noise records and the very same limit.
Apply the recorded Gaussian recovery in the joint filtration, before any
enlargement revealing the whole lower sample at time zero. -/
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

def WhiteJointLayer {W : WhiteNoise P F}
    (s : Gaussian.WeakSolution W γ μ Z u) (ν : FiniteMeasure ℝ) : Prop :=
    ∃ (A B : WhiteNoise (twice P) (productF P F)) (V : ℕ → Paths.Field (Twice P)),
      (∀ C, A.value C = W.value C ∘ Triangle.first P) ∧
      (∀ C, B.value C = W.value C ∘ Triangle.second P) ∧ whitePair A B ∧
      Gaussian.WeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
        (Inclusion.field (Triangle.first P) u) ∧
      Approx (.white B) (whiteParam s) ν (Inclusion.field (Triangle.first P) u) V ∧
      Paper (.white B) γ ν (Inclusion.field (Triangle.first P) u) (numbered V) ∧
      Conclusion (twice P) ν V ∧
      ∃ (φ : ℕ → ℕ) (Q : Measure (Twice P × Space)) (_ : IsProbabilityMeasure Q)
        (A' B' : WhiteNoise (prob Q) (history Q (productF P F))),
        WhiteLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
          (Inclusion.field (Triangle.first P) u) V Q φ A' B' ∧
        FullLaw (twice P) (Inclusion.field (Triangle.first P) u) V φ Q
          (fun ω => (whiteRead A ω,whiteRead B ω)) (fun z => (whiteRead A' z,whiteRead B' z)) ∧
        Layers P F 2 γ μ Z u Q ∧
        (∃ D : WhiteNoise (prob Q) (wideF Q F),
          (∀ C, D.value C = B'.value C) ∧ WhiteRecord D address (Limit.white B ∘ old Q)) ∧
        ∃ (κ : Kernel Ω (Space × WhiteData)) (_ : IsMarkovKernel κ),
          DriverKernel P F 2 γ u Q (whiteRead W) (whiteRead B) (whiteRead B') κ ∧
          Gaussian.WeakSolution A' γ μ (Inclusion.process (lowerSide P Q) Z)
            (Inclusion.field (lowerSide P Q) u) ∧
          ∃ Y : Paths.Process (Sample Q),
            Paths.WeakData (prob Q) (jointF Q F) 2 ν Y (difference Q) ∧
            ∃ pg : Paths.PredictableField (jointF Q F).predictable
              (Triangle.source 2 γ (Inclusion.field (lowerSide P Q) u) (difference Q)),
              ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity B' 1 ν Y
                (Triangle.source 2 γ (Inclusion.field (lowerSide P Q) u) (difference Q)) pg f hf

theorem white_joint_layer {W : WhiteNoise P F}
    (s : Gaussian.WeakSolution W γ μ Z u) (ν : FiniteMeasure ℝ) :
    WhiteJointLayer s ν := by
  obtain ⟨A,B,V,hA,hB,pair,sl,q,pa,c,φ,Q,hQ,A',B',l,p,ly,held,κ,pk,hk⟩ :=
    original_white s ν
  have res := l.rational_residual q (heat_test ν)
  obtain ⟨Y,hy,pg,eq⟩ := white_increment l.obs (admissible (whiteParam s))
    (B:=B) (W:=B') (idx:=address) (δ:=ν) (fun _ => white_record B) l.record₂ res
  exact ⟨A,B,V,hA,hB,pair,sl,q,pa,c,φ,Q,hQ,A',B',l,p,ly,held,κ,pk,hk,l.lower,Y,hy,pg,eq⟩

theorem white_layer_given {W : WhiteNoise P F}
    (s : Gaussian.WeakSolution W γ μ Z u) (ν : FiniteMeasure ℝ) :
    LayerAt 2 γ μ ν := by
  obtain ⟨A,B,V,hA,hB,pair,sl,q,pa,c,φ,Q,hQ,A',B',l,p,ly,held,κ,pk,hk,low,Y,hy,pg,eq⟩ :=
    white_joint_layer s ν
  exact ⟨Sample Q,inferInstance,prob Q,inferInstance,jointF Q F,inferInstance,inferInstance,
    Inclusion.process (lowerSide P Q) Z,Y,Inclusion.field (lowerSide P Q) u,difference Q,
    Or.inl ⟨rfl,A',B',l.pair,low,hy,pg,eq⟩⟩

end SHEUnified.BoundaryFive
end

#check @SHEUnified.BoundaryFive.WhiteJointLayer
#print axioms SHEUnified.BoundaryFive.WhiteJointLayer
#check @SHEUnified.BoundaryFive.white_joint_layer
#print axioms SHEUnified.BoundaryFive.white_joint_layer
#check @SHEUnified.BoundaryFive.white_layer_given
#print axioms SHEUnified.BoundaryFive.white_layer_given
