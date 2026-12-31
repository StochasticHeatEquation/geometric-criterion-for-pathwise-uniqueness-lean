import TriHeatCommon
import TriHeatWhiteLaw
import EWhiteResidual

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


/-- Give the same actual increment process and the law used to construct it.
There is neither a residual hypothesis nor a separate assumed limiting equation. -/
def WhiteRecovered {W : WhiteNoise P F}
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
        ∃ (κ : Kernel Ω (Space × WhiteData)) (_ : IsMarkovKernel κ),
          DriverKernel P F 2 γ u Q (whiteRead W) (whiteRead B) (whiteRead B') κ ∧
          Gaussian.WeakSolution A' γ μ (Inclusion.process (lowerSide P Q) Z)
            (Inclusion.field (lowerSide P Q) u) ∧
          ∃ D : WhiteNoise (prob Q) (wideF Q F),
            (∀ C, D.value C = B'.value C) ∧
            WhiteRecord D address (Limit.white B ∘ old Q) ∧
            DriverKernel P F 2 γ u Q (whiteRead W) (whiteRead B) (whiteRead D) κ ∧ ∃ Y,
            Paths.WeakData (prob Q) (jointF Q F) 2 ν Y (difference Q) ∧
            Shift.RandomPaths (prob Q) (jointF Q F) 2 (fun _ => ν) Y (difference Q) ∧
            Paths.WeakData (prob Q) (wideF Q F) 2 ν Y (difference Q) ∧
            ∃ pg : Paths.PredictableField (wideF Q F).predictable
                (Triangle.source 2 γ (Inclusion.field (lowerSide P Q) u) (difference Q)),
              ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity D 1 ν Y
                (Triangle.source 2 γ (Inclusion.field (lowerSide P Q) u) (difference Q)) pg f hf

theorem WhiteComplete.recover {W : WhiteNoise P F}
    {s : Gaussian.WeakSolution W γ μ Z u} (l : WhiteComplete s ν) (d : WhiteHeatTest ν) :
    WhiteRecovered s ν := by
  obtain ⟨A,B,V,hA,hB,pair,sl,q,pa,c,φ,Q,hQ,A',B',r,p,layers,_,κ,pk,hk⟩ := l
  have res := r.rational_residual q d
  obtain ⟨_,D,hd,hY⟩ := r.recover_common s sl hB q res
  refine ⟨A,B,V,hA,hB,pair,sl,q,pa,c,φ,Q,hQ,A',B',r,p,layers,κ,pk,hk,r.lower,
    D,hd,?_,?_,hY⟩
  · intro i c hc
    rw [hd,r.second]
    exact (retain (productF P F) r.joint.old_law).law.quasiMeasurePreserving.ae
      (white_record B i c hc)
  · have e : whiteRead D = whiteRead B' := white_read_copy (p:=id) hd
    rw [e]
    exact hk

/-- Positivity A and the deterministic heat test D are the two external steps
for the enlarged assertion. Only A enters the approximation itself. -/
theorem white_recovered {W : WhiteNoise P F}
    (s : Gaussian.WeakSolution W γ μ Z u) (ν : FiniteMeasure ℝ)
    (cmp : ∀ B : WhiteNoise (twice P) (productF P F),
      (∀ C, B.value C = W.value C ∘ Triangle.second P) → WhiteSign B)
    (d : WhiteHeatTest ν) : WhiteRecovered s ν :=
  (white_paired_scope s ν cmp).recover d


end SHEUnified.TriHeat
end
