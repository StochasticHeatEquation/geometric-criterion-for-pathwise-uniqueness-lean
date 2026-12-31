import Unified.DotTakeover.Zoom.RealShort
import Unified.DotTakeover.Zoom.Final

noncomputable section
open MeasureTheory Set Filter Unified
open Unified.Local16
open Unified.Local16.Strong (Fixed)
open Unified.Local17.Physical (FM powerIndex)
open scoped NNReal ENNReal
namespace Unified.DotTakeover.Zoom
universe v

theorem final_interval_profile_original {α γ q b C : ℝ} (ha : RootAux.Admissible α γ)
    (hj : α*γ < q) (hq : q < α) (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) :
    let k := powerIndex α γ
    ∃ C' : ℝ, 0 < C' ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {d : ClockRoot.Driver P F α} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
        (B : Fixed α), SchemePath d B.scheme γ μ X u →
        ∀ s x : ℝ, 0 ≤ s → ∀ A : ℝ, 1 ≤ A →
        let E := {z | A < supProfile (X (s+b^N).toNNReal z) (b^N) k x}
        MeasurableSet[F (s+b^N).toNNReal] E ∧
        ∀ᵐ z ∂P.restrict (initial X b k s x C N),
          (P[flag E | F s.toNNReal]) z ≤ C' * A^(-q) := by
  obtain ⟨M,hm,short⟩ := short_actual.{v} ha hj hq
  exact final_interval_profile ha hj hq hb hb' hc hm short

end Unified.DotTakeover.Zoom
