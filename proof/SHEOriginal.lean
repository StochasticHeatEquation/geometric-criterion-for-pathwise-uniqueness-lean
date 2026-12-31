import STV8Historical28
import SHEUnified
import GrowthOriginal20
import GrowthSupply20
import QZHistoricalReturn
import Unified.DotTakeover.SeparationUnifiedOriginal

/-! Final consumers of the original finite record, in the same probability universes. -/

noncomputable section
open MeasureTheory Set Unified SheTheorem SHEClosed.Joint
open scoped NNReal ENNReal Topology
namespace SHEUnified.OriginalSeparation
open L40 BoundaryFive CriticalGeometry
universe w
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem original_paper : PaperTheorem.{w} :=
  unified_iff_r29.mp unified_original

/-- The full statement. The dimension is fixed before the initial measure. -/
theorem theorem_1_2 :
  ∀ α γ : ℝ, ∀ ha : 1 < α, α ≤ 2 → 1/α ≤ γ → γ < 1 →
    ∃ D : ℝ, 0 < D ∧ D < 1 ∧ ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      if h : α < 2 then
        let a : Stable.Index := ⟨α,ha,h⟩
        (∃ (S : Type) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
          (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
          (N : Stable.MarkedPRM a P F) (X : Paths.Process S) (u : Paths.Field S),
          Stable.LocalWeakSolution N γ μ X u) ∧
        (∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
          (N : Stable.MarkedPRM a P F) {X : Paths.Process S} {u : Paths.Field S},
          Stable.LocalWeakSolution N γ μ X u →
          ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P,
            (∃ f : ℝ → ℝ≥0, Continuous f ∧ (X t ω : Measure ℝ) = Paths.densityMeasure f) ∧
            ∀ f : ℝ → ℝ≥0, (Continuous f ∧ (X t ω : Measure ℝ) = Paths.densityMeasure f) →
              let Γ := frontier {x | (f x : ℝ) = 0}
              ∀ I : Set ℝ, IsOpen I → I.OrdConnected → (Γ ∩ I).Nonempty →
                dimH (Γ ∩ I) = ENNReal.ofReal D) ∧
        ((∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
          (N : Stable.MarkedPRM a P F) {X Y : Paths.Process S} {u v : Paths.Field S},
          Stable.LocalWeakSolution N γ μ X u → Stable.LocalWeakSolution N γ μ Y v →
          ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) ↔ D ≤ (3-α)/(α*(1-γ))-1)
      else
        (∃ (S : Type) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
          (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
          (W : WhiteNoise P F) (X : Paths.Process S) (u : Paths.Field S),
          Gaussian.WeakSolution W γ μ X u) ∧
        (∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
          (W : WhiteNoise P F) {X : Paths.Process S} {u : Paths.Field S},
          Gaussian.WeakSolution W γ μ X u →
          ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P,
            (∃ f : ℝ → ℝ≥0, Continuous f ∧ (X t ω : Measure ℝ) = Paths.densityMeasure f) ∧
            ∀ f : ℝ → ℝ≥0, (Continuous f ∧ (X t ω : Measure ℝ) = Paths.densityMeasure f) →
              let Γ := frontier {x | (f x : ℝ) = 0}
              ∀ I : Set ℝ, IsOpen I → I.OrdConnected → (Γ ∩ I).Nonempty →
                dimH (Γ ∩ I) = ENNReal.ofReal D) ∧
        ((∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
          (W : WhiteNoise P F) {X Y : Paths.Process S} {u v : Paths.Field S},
          Gaussian.WeakSolution W γ μ X u → Gaussian.WeakSolution W γ μ Y v →
          ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) ↔ D ≤ (3-α)/(α*(1-γ))-1) :=
  unified_original.{w}

end SHEUnified.OriginalSeparation
end

