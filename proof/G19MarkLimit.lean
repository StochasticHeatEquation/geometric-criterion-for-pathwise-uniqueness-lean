import G19Observe
import G19LimitDrivers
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

theorem actual_marked_limit {D B : MarkedPRM a P F} (pair : markedPair D B)
    (h : Admissible a.val γ) (hu : LocalWeakSolution D γ μ U u)
    (lu : LocalField P u) (hv : StageFields P F v)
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
        LocalIdentity B' 1 δ V (source a.val γ (Inclusion.field p u) z) f := by
  obtain ⟨Λ,l,Q,hq,J,hc,hr,p,Z,k,hp,o⟩ :=
    observe_joint hu.paths.predictable lu hv (stable_meas B)
  obtain ⟨D',B',pair',hd,hb,cd,cb,rb⟩ := hp.marked pair
  have ti (i : ℕ) : Tests P (I (k i)) := stable_tests (D:=B)
    ((exponent h).stage_inputs (o.before i) (k i)) (fun f t => I (k i) t f) (hi (k i))
  have residual := average_residual (fun i => (o.before i).xv) ti (fun i => eq (k i))
  obtain ⟨V,pv,inc⟩ := marked_increment (I:=I ∘ k) o h (fun i => stable_record B)
    rb (fun i => hi (k i)) residual
  exact ⟨Λ,l,Q,hq,J,hc,hr,p,D',B',V,display Z,hp,pair',hd,hb,cd,cb,
    retained_marked hp.toRetains hd hu,pv,represented_local coords o.after.xv o.after.pv,inc⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.actual_marked_limit
#print axioms SHEUnified.Group19.Triangle.actual_marked_limit

