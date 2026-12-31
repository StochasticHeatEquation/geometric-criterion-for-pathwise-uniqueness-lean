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
def WhiteComplete {W : WhiteNoise P F}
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
          DriverKernel P F 2 γ u Q (whiteRead W) (whiteRead B) (whiteRead B') κ

/-- The only open input here is positivity on the actual second copy. -/
theorem white_paired_scope {W : WhiteNoise P F}
    (s : Gaussian.WeakSolution W γ μ Z u) (ν : FiniteMeasure ℝ)
    (cmp : ∀ B : WhiteNoise (twice P) (productF P F),
      (∀ C, B.value C = W.value C ∘ Triangle.second P) → WhiteSign B) :
    WhiteComplete s ν := by
  obtain ⟨A,B,hA,hB,pair⟩ := white_copy W
  have sl := retained_white (first_retains P F) hA s
  obtain ⟨V,q⟩ := finite_white B (whiteParam sl) ν
    (Group02.RegDensity.pred (white_lower sl)) (cmp B hB)
  obtain ⟨c,φ,Q,hQ,A',B',l,p⟩ := white_paired sl pair q
  obtain ⟨r,f⟩ := l.frozen s sl hB q
  obtain ⟨κ,pk,hk⟩ := l.kernel s sl hB q
  refine ⟨A,B,V,hA,hB,pair,sl,q,q.paper c,c,φ,Q,hQ,A',B',l,p,r,f,κ,pk,?_⟩
  exact hk.driver l.joint (whiteRead_meas W) (whiteRead_meas B) (whiteRead_meas B')
    (Filter.EventuallyEq.of_eq (white_read_copy hB))
    (Filter.EventuallyEq.of_eq (white_read_copy l.second))


end SHEUnified.TriHeat
end
