import L16StrictLayers

/-! Check the original existential on the common filtration with no
abbreviation for the coupling or its two driver clauses. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open SHEUnified.Group19.Triangle
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
local notation "FM" => FiniteMeasure ℝ
set_option maxRecDepth 2200
set_option maxHeartbeats 2200000

theorem strict_joint_original {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (strict : 1 < α*γ) (ν δ : FM) (hn : ν ≠ 0) (hd : δ ≠ 0)
    (sm : Local17.Physical.moment δ 4 < 1)
    (lt : Local17.Physical.moment δ 4 < Local17.Physical.moment ν 4) :
  ∃ (S : Type) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
    (U Z : Paths.Process S) (u z : Paths.Field S),
    (α = 2 ∧ ∃ W B : WhiteNoise P F,
      whitePair W B ∧ Gaussian.WeakSolution W γ ν U u ∧
      Paths.WeakData P F 2 δ Z z ∧
      ∃ pg : Paths.PredictableField F.predictable (source 2 γ u z),
        ∀ f, ∀ hf : Gaussian.IsTest f,
          Gaussian.WeakIdentity B 1 δ Z (source 2 γ u z) pg f hf) ∨
    (∃ a : Stable.Index, α = a.val ∧ ∃ D B : Stable.MarkedPRM a P F,
      markedPair D B ∧ Stable.LocalWeakSolution D γ ν U u ∧
      Paths.WeakData P F a.val δ Z z ∧
      ∀ f, Gaussian.IsTest f → Stable.LocalIdentity B 1 δ Z (source a.val γ u z) f) :=
  strict_layers_actual ha hg strict ν δ hn hd sm lt

end SHEUnified.BoundaryFive
end

#check @SHEUnified.BoundaryFive.strict_joint_original
#print axioms SHEUnified.BoundaryFive.strict_joint_original
