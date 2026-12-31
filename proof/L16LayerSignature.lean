import G19DProduct
import G19DRecovery
import Unified.Local17.PhysicalMoment

/-! The two definitions are verbatim source slices from the L15 R14
open interface. They do not import rotation or any downstream result.
In a merged build use exactly one owner for these declarations. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open SHEUnified.Group19.Triangle
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ

def LayerAt (α γ : ℝ) (ν δ : FM) : Prop :=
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
      ∀ f, Gaussian.IsTest f → Stable.LocalIdentity B 1 δ Z (source a.val γ u z) f)

def StrictLayers (α γ : ℝ) : Prop :=
  1 < α*γ → ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 →
    Local17.Physical.moment δ 4 < 1 →
    Local17.Physical.moment δ 4 < Local17.Physical.moment ν 4 →
    LayerAt α γ ν δ

end SHEUnified.BoundaryFive
end

#check @SHEUnified.BoundaryFive.LayerAt
#print axioms SHEUnified.BoundaryFive.LayerAt
#check @SHEUnified.BoundaryFive.StrictLayers
#print axioms SHEUnified.BoundaryFive.StrictLayers
