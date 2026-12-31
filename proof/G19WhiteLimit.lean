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

def stageMultiplier (h : Admissible 2 γ) (B : WhiteNoise P F)
    (pu : Paths.PredictableField F.predictable u) (lu : LocalField P u)
    (hv : StageFields P F v) (n : ℕ) :
    Gaussian.Multiplier B 1 ((exponent h).stageField n u (v n)) :=
  ⟨(exponent h).stage_inputs (x:=joinSample (path u) (path (v n)))
    ⟨pu,hv.pred n,limit_rep pu lu,limit_rep (hv.pred n) (hv.localCost n)⟩ n⟩

theorem actual_white_limit {W B : WhiteNoise P F} (pair : whitePair W B)
    (h : Admissible 2 γ) (hu : Gaussian.WeakSolution W γ μ U u)
    (lu : LocalField P u) (hv : StageFields P F v)
    (eq : ∀ n, Averaged P δ (v n) (stageMultiplier h B hu.paths.predictable lu hv n).noise) :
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
          Gaussian.WeakIdentity B' 1 δ V (source 2 γ (Inclusion.field p u) z) pg f hf := by
  obtain ⟨Λ,l,Q,hq,J,hc,hr,p,Z,k,hp,o⟩ :=
    observe_joint hu.paths.predictable lu hv (white_meas B)
  obtain ⟨W',B',pair',hw,hb,rb⟩ := hp.white pair
  have residual := average_residual (fun i => (o.before i).xv)
    (fun i => white_tests (stageMultiplier h B hu.paths.predictable lu hv (k i)))
    (fun i => eq (k i))
  obtain ⟨V,pv,inc⟩ := white_increment o h (fun i => white_record B) rb residual
  exact ⟨Λ,l,Q,hq,J,hc,hr,p,W',B',V,display Z,hp,pair',hw,hb,
    retained_white hp.toRetains hw hu,pv,represented_local coords o.after.xv o.after.pv,inc⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.stageMultiplier
#print axioms SHEUnified.Group19.Triangle.stageMultiplier
#check @SHEUnified.Group19.Triangle.actual_white_limit
#print axioms SHEUnified.Group19.Triangle.actual_white_limit

