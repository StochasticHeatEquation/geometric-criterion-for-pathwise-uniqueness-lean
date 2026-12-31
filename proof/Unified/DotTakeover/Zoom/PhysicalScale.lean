import Unified.DotTakeover.Zoom.ScaleOriginal

noncomputable section
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Local16
open Unified.Local16.Strong (Fixed)
open Unified.Local17.Physical (FM powerIndex full white_actual_law jump_actual_law)
open scoped NNReal ENNReal
namespace Unified.DotTakeover.Zoom
universe v w

theorem good_scale_transition_white {γ q r : ℝ}
    (ha : RootAux.Admissible 2 γ) (hj : 2*γ < q) (hq : q < 2) (hr : 0 < r) :
    let Q := Shift.whiteKernel.{w} (γ:=γ) ⟨ha.power,ha.sub⟩
    let k := powerIndex 2 γ
    let c := c₀ 2 (2*γ) q
    ∀ b L ε : ℝ, 0 < b → b < 1 → 0 < L → 0 < ε →
    (∀ ν ∈ Local18.box (2*L), 8*b^r ≤ (full Q k b ν).real (inside L ε)) →
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {d : ClockRoot.Driver P F 2} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
        (B : Fixed 2), B.ξ ≤ ξ → Icc (-R) R ⊆ B.A →
        SchemePath d B.scheme γ μ X u → ∀ t x : ℝ, 1 ≤ t → t ≤ 2 → |x| ≤ 1 → ∀ i < N,
          let E := success X b k L K c q t x i
          MeasurableSet[F ((t-b^(i+1)).toNNReal)] E ∧
          ∀ᵐ z ∂P.restrict (level X b k L t x i),
            b^r ≤ (P[flag E | F ((t-b^i).toNNReal)]) z := by
  exact good_scale_transition_original (white_actual_law.{w} ⟨ha.power,ha.sub⟩) ha hj hq hr

theorem good_scale_transition_marked {δ : Stable.Index} {γ q r : ℝ}
    (ha : RootAux.Admissible δ.val γ) (hj : δ.val*γ < q) (hq : q < δ.val) (hr : 0 < r) :
    let Q := Shift.jumpKernel.{w} (b:=δ) (γ:=γ) ⟨ha.power,ha.sub⟩
    let k := powerIndex δ.val γ
    let c := c₀ δ.val (δ.val*γ) q
    ∀ b L ε : ℝ, 0 < b → b < 1 → 0 < L → 0 < ε →
    (∀ ν ∈ Local18.box (2*L), 8*b^r ≤ (full Q k b ν).real (inside L ε)) →
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {d : ClockRoot.Driver P F δ.val} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
        (B : Fixed δ.val), B.ξ ≤ ξ → Icc (-R) R ⊆ B.A →
        SchemePath d B.scheme γ μ X u → ∀ t x : ℝ, 1 ≤ t → t ≤ 2 → |x| ≤ 1 → ∀ i < N,
          let E := success X b k L K c q t x i
          MeasurableSet[F ((t-b^(i+1)).toNNReal)] E ∧
          ∀ᵐ z ∂P.restrict (level X b k L t x i),
            b^r ≤ (P[flag E | F ((t-b^i).toNNReal)]) z := by
  exact good_scale_transition_original (jump_actual_law.{w} (a:=δ) ⟨ha.power,ha.sub⟩) ha hj hq hr

end Unified.DotTakeover.Zoom
