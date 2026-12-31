import Unified.Local18.BoxLower

/-! Signature adapter for the separate CriticalGeometry project at
24c8b2aa. The hypotheses below are supplied by intervalCrossing,
detectsMeas 0 1, focusMeas, focusProfile and zoomKernel respectively. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Unified.Shift
open scoped NNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

theorem from_geometry {K : ℝ≥0 → Kernel FM FM} {k : ℝ}
    (focus : ℝ → ℝ → ℝ → FM → FM)
    (cross : ∀ {S : Set ℝ}, IsClosed S → ∀ {a b : ℝ},
      (frontier S ∩ Ioo a b).Nonempty ↔
        (∃ x ∈ Ioo a b, x ∈ S) ∧ (∃ y ∈ Ioo a b, y ∉ S))
    (me : MeasurableSet unitEvent) (mf : ∀ s k x, Measurable (focus s k x))
    (profile : ∀ {ν : FM} {f : ℝ → ℝ≥0} {s : ℝ}, Continuous f →
      (ν : Measure ℝ) = Paths.densityMeasure f → 0 < s → ∀ k x : ℝ,
      ∃ c : ℝ≥0, 0 < c ∧ (focus s k x ν : Measure ℝ) =
        Paths.densityMeasure (fun z => c * f (z*Real.sqrt s + x)))
    (scale : ∀ s t x : ℝ, 0 < s → 0 ≤ t → t ≤ s → ∀ μ : FM,
      (K t.toNNReal μ).map (focus s k x) = K (t/s).toNNReal (focus s k x μ)) :
    ZoomInputs K (fun b => focus b k 0) := by
  refine ⟨fun _ h a b => (cross h).mpr ⟨a,b⟩,me,fun b _ => mf b k 0,?_,?_⟩
  · exact fun b hb η hη => profile (recoveredProfile η).continuous (recover_spec hη) hb.1 k 0
  intro b hb μ
  simpa only [div_self hb.1.ne', Real.toNNReal_one] using scale b b 0 hb.1 hb.1.le le_rfl μ

end Unified.Local18
