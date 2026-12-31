import Actual.StableJoint
import Actual.FullSolution
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Regularity
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM δ P F)
    (μ : FiniteMeasure ℝ) (hμ : μ ≠ 0) (hg : 1/δ.val ≤ γ) (hg' : γ < 1)

include hμ hg hg' in
/-- Weak existence over an extension of *any* space already carrying the
marked PRM. The first projection preserves the probability, the filtration,
the entire random measure and each chosen count version. The conclusion
does not assert that the field descends to the old space. -/
theorem stable_exists :
    ∃ (Q : Measure (Ω × State)) (_ : IsProbabilityMeasure Q)
      (B : MarkedPRM δ (extended Q) (joined Q F)),
      MeasurePreserving (outcome Q) (extended Q) P ∧
      (∀ t, (F t).comap (outcome Q) ≤ joined Q F t) ∧
      B.N = D.N ∘ outcome Q ∧ (∀ A, B.count A = D.count A ∘ outcome Q) ∧
      (joined Q F).IsComplete (extended Q) ∧ (joined Q F).IsRightContinuous ∧
      path (display (Prod.fst ∘ added Q)) = Prod.fst ∘ added Q ∧
      ∃ Y : Paths.Process (Extension Q), LocalSolution B γ μ Y (display (Prod.fst ∘ added Q)) := by
  let j := fun n : ℕ => n+1
  have hp : ∀ n, 0 < j n := fun _ => Nat.succ_pos _
  have hj : StrictMono j := fun _ _ h => Nat.succ_lt_succ h
  obtain ⟨φ,Q,hQ,B,hφ,hq,_,he,hc,law⟩ := stable_joint D μ hp hj.tendsto_atTop .power hg hg'
  refine ⟨Q,hQ,B,preserves hq,embed_past Q F,he,hc,inferInstance,inferInstance,?_⟩
  exact stable_full B (fun _ => D) μ hμ (k:=j ∘ φ) (fun n => hp (φ n))
    (hj.comp hφ).tendsto_atTop hg hg' (added_past Q F) law

end SHEClosed.Actual.Tight
