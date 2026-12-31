import G19TriLimits
import G19PRM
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


theorem stable_from_increment {D B : MarkedPRM a P F} {V : Paths.Process Ω} {z : Paths.Field Ω}
    (pair : markedPair D B) (hu : LocalWeakSolution D γ μ U u)
    (hz : Paths.WeakData P F a.val δ V z)
    (eq : ∀ f, Gaussian.IsTest f → LocalIdentity B 1 δ V (source a.val γ u z) f) :
    ∃ A : MarkedPRM a P F,
      A.N = scaledSum D B (leftWeight a.val γ u z) (rightWeight a.val γ u z) ∧
      MarkedOutput D B A γ μ δ U V u z := by
  obtain ⟨A,hA,rot⟩ := normalized_rescaling pair (concrete_weights
    (zero_lt_one.trans a.property.1) hu.admissible.1 hu.paths.predictable hz.predictable)
  exact ⟨A,hA,marked_output pair hu hz eq
    (marked_substitution hu.admissible.1 hu.paths.predictable hz.predictable rot)⟩

theorem stable_from_stages {D B : MarkedPRM a P F} (pair : markedPair D B)
    (h : Admissible a.val γ) (hu : LocalWeakSolution D γ μ U u)
    (hv : StageFields P F v)
    {I : ℕ → ℝ≥0 → Test → Ω → ℝ}
    (hi : ∀ n, MarkTests B ((exponent h).stageField n u (v n)) (I n))
    (eq : ∀ n, Averaged P δ (v n) (I n)) :
    ∃ (Λ : Type w) (l : MeasurableSpace Λ) (Q : Measure Λ)
      (_ : IsProbabilityMeasure Q) (J : Filtration ℝ≥0 l) (_ : J.IsComplete Q)
      (_ : J.IsRightContinuous) (p : Λ → Ω) (D' B' A : MarkedPRM a Q J)
      (V : Paths.Process Λ) (z : Paths.Field Λ),
      Protects P F Q J p ∧ markedPair D' B' ∧
      D'.N = D.N ∘ p ∧ B'.N = B.N ∘ p ∧
      (∀ A, D'.count A = D.count A ∘ p) ∧ (∀ A, B'.count A = B.count A ∘ p) ∧
      A.N = scaledSum D' B' (leftWeight a.val γ (Inclusion.field p u) z)
        (rightWeight a.val γ (Inclusion.field p u) z) ∧
      MarkedOutput D' B' A γ μ δ (process p U) V (Inclusion.field p u) z := by
  obtain ⟨Λ,l,Q,hq,J,hc,hr,p,D',B',V,z,hp,pair',hd,hb,cd,cb,lower,hz,_,inc⟩ :=
    marked_triangular pair h hu hv hi eq
  obtain ⟨A,hA,out⟩ := stable_from_increment pair' lower hz inc
  exact ⟨Λ,l,Q,hq,J,hc,hr,p,D',B',A,V,z,hp,pair',hd,hb,cd,cb,hA,out⟩

theorem stable_coupling {D B : MarkedPRM a P F} (pair : markedPair D B)
    (h : Admissible a.val γ) (hu : LocalWeakSolution D γ μ U u)
    (hv : StageFields P F v)
    {I : ℕ → ℝ≥0 → Test → Ω → ℝ}
    (hi : ∀ n, MarkTests B ((exponent h).stageField n u (v n)) (I n))
    (eq : ∀ n, Averaged P δ (v n) (I n)) :
    Nonempty (Coupling.{w} (some a) γ μ δ) := by
  obtain ⟨Λ,l,Q,hq,J,hc,hr,p,D',B',A,V,z,_,_,_,_,_,_,_,out⟩ :=
    stable_from_stages pair h hu hv hi eq
  exact ⟨{ Ω := Λ, P := Q, F := J, U := process p U, V := V, u := Inclusion.field p u,
           v := z, actual := ⟨D',B',A,out⟩ }⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.stable_from_increment
#print axioms SHEUnified.Group19.Triangle.stable_from_increment
#check @SHEUnified.Group19.Triangle.stable_from_stages
#print axioms SHEUnified.Group19.Triangle.stable_from_stages
#check @SHEUnified.Group19.Triangle.stable_coupling
#print axioms SHEUnified.Group19.Triangle.stable_coupling

