import Unified.Theory12.Stability
import Unified.Theory12.TestNoise

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

/-- Add a zero cost, zero feedback index. No site process at mesh 1 is required. -/
def prependZero {α : Type*} [Zero α] (b : ℕ → α) : ℕ → α
  | 0 => 0
  | n+1 => b n

theorem mild_stability_succ {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {s y : α → ℝ} {b : ℕ → α → ℝ} {T C L : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hs : Measurable s) (hy : Measurable y)
    (hb : ∀ n, Measurable (b n)) (hi : ∀ n η, 0 ≤ η →
      Integrable (fun z => weight η (s z) * b n z ^ 2) μ)
    {E R : ℕ → ℝ → ℝ}
    (hnn : ∀ n η, 0 ≤ η → 0 ≤ E n η)
    (hw : ∀ n η, 0 ≤ η → weight η T * E n 0 ≤ E n η)
    (hr : ∀ η, 0 ≤ η → Tendsto (fun n => R n η) atTop (𝓝 0))
    (hl : ∀ n η, 0 ≤ η → (∫ z, weight η (s z) * b n z ^ 2 ∂μ) ≤ L * E n η)
    (hm : ∀ n η, 0 ≤ η → E n η ≤ R n η +
      C * ∫ p : ℝ × ℝ, weight η p.1 *
        ∫ z, (gridImpulse (n+2) T (s z) (y z) p * b n z)^2 ∂μ) :
    Tendsto (fun n => E n 0) atTop (𝓝 0) := by
  have ha : Tendsto (fun n => prependZero E n 0) atTop (𝓝 0) := by
    refine mild_stability (μ := μ) (b := prependZero b) (R := prependZero R)
      (E := prependZero E) (L := L) hT hC hs hy ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (_ | n)
      · exact measurable_const
      · exact hb n
    · rintro (_ | n) η hη
      · simp [prependZero]
      · exact hi n η hη
    · rintro (_ | n) η hη
      · exact le_rfl
      · exact hnn n η hη
    · rintro (_ | n) η hη
      · simp [prependZero]
      · exact hw n η hη
    · intro η hη
      apply (tendsto_add_atTop_iff_nat 1).mp
      exact hr η hη
    · rintro (_ | n) η hη
      · simp [prependZero]
      · exact hl n η hη
    · rintro (_ | n) η hη
      · simp [prependZero]
      · exact hm n η hη
  exact ha.comp (tendsto_add_atTop_nat 1)

theorem test_varying_succ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : α → ℝ × ℝ} {f : α → ℝ} {u : ℕ → α → ℝ}
    (v : ℝ) (g : ℝ →ᵇ ℝ) (hq : Measurable q)
    (hi : MemLp f 2 μ) (hu : ∀ n, MemLp (u n) 2 μ)
    (hl : Tendsto (fun n => ∫ z, (u n z - f z)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (gridTest (n+1) v g (q z) * u n z - lineTest v g (q z) * f z)^2 ∂μ)
      atTop (𝓝 0) := by
  have hm : ∀ n, MemLp (prependZero u n) 2 μ := by
    rintro (_ | n)
    · exact MemLp.zero
    · exact hu n
  have he : Tendsto (fun n => ∫ z, (prependZero u n z - f z)^2 ∂μ) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hl
  exact (test_varying v g hq hi hm he).comp (tendsto_add_atTop_nat 1)

end Unified.Theory12
