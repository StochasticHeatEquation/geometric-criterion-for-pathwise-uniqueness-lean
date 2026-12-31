import G19LowerEnergy
import G19Shared
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab
open scoped CompactlySupported
attribute [local instance] batch_metric
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {v : ℕ → Paths.Field Ω} {U : Paths.Process Ω}
    {μ δ : FiniteMeasure ℝ} {a : Stable.Index} {γ : ℝ}

theorem white_triangular {W B : WhiteNoise P F} (pair : whitePair W B)
    (h : Admissible 2 γ) (hu : Gaussian.WeakSolution W γ μ U u)
    (hv : StageFields P F v)
    (eq : ∀ n, Averaged P δ (v n) (stageMultiplier h B hu.paths.predictable (white_local_full hu) hv n).noise) :
    ∃ (Λ : Type w) (l : MeasurableSpace Λ) (Q : Measure Λ)
      (_ : IsProbabilityMeasure Q) (J : Filtration ℝ≥0 l) (_ : J.IsComplete Q)
      (_ : J.IsRightContinuous) (p : Λ → Ω) (W' B' : WhiteNoise Q J)
      (V : Paths.Process Λ) (z : Paths.Field Λ),
      Protects P F Q J p ∧ whitePair W' B' ∧
      (∀ A, W'.value A = W.value A ∘ p) ∧ (∀ A, B'.value A = B.value A ∘ p) ∧
      Gaussian.WeakSolution W' γ μ (process p U) (Inclusion.field p u) ∧
      Paths.WeakData Q J 2 δ V z ∧ LocalField Q z ∧
      ∃ pg : Paths.PredictableField J.predictable (source 2 γ (Inclusion.field p u) z),
        ∀ f, ∀ hf : Gaussian.IsTest f,
          Gaussian.WeakIdentity B' 1 δ V (source 2 γ (Inclusion.field p u) z) pg f hf :=
  actual_white_limit pair h hu (white_local_full hu) hv eq

theorem marked_triangular {D B : MarkedPRM a P F} (pair : markedPair D B)
    (h : Admissible a.val γ) (hu : LocalWeakSolution D γ μ U u)
    (hv : StageFields P F v)
    {I : ℕ → ℝ≥0 → Test → Ω → ℝ}
    (hi : ∀ n, MarkTests B ((exponent h).stageField n u (v n)) (I n))
    (eq : ∀ n, Averaged P δ (v n) (I n)) :
    ∃ (Λ : Type w) (l : MeasurableSpace Λ) (Q : Measure Λ)
      (_ : IsProbabilityMeasure Q) (J : Filtration ℝ≥0 l) (_ : J.IsComplete Q)
      (_ : J.IsRightContinuous) (p : Λ → Ω) (D' B' : MarkedPRM a Q J)
      (V : Paths.Process Λ) (z : Paths.Field Λ),
      Protects P F Q J p ∧ markedPair D' B' ∧
      D'.N = D.N ∘ p ∧ B'.N = B.N ∘ p ∧
      (∀ A, D'.count A = D.count A ∘ p) ∧ (∀ A, B'.count A = B.count A ∘ p) ∧
      LocalWeakSolution D' γ μ (process p U) (Inclusion.field p u) ∧
      Paths.WeakData Q J a.val δ V z ∧ LocalField Q z ∧
      ∀ f, Gaussian.IsTest f →
        LocalIdentity B' 1 δ V (source a.val γ (Inclusion.field p u) z) f :=
  actual_marked_limit pair h hu (marked_local_full hu) hv hi eq

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.white_triangular
#print axioms SHEUnified.Group19.Triangle.white_triangular
#check @SHEUnified.Group19.Triangle.marked_triangular
#print axioms SHEUnified.Group19.Triangle.marked_triangular

