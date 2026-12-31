import Actual.Coexist
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Inclusion
open SheTheorem Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l} {p : Λ → Ω}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {δ : Index} {H : ℝ≥0 → Ω → ℝ → ℝ}
open Tight.Series TopologicalSpace
attribute [local instance] Slice.measure_borel Slice.measure_countable
variable {Y : Paths.Process Ω} {v : Paths.Field Ω} {ν : FiniteMeasure ℝ}

/-- A failed comparison is witnessed at a deterministic strictly positive
time from one countable dense set. -/
theorem difference_at_time (hx : Paths.WeakData P F a μ X u)
    (hy : Paths.WeakData P F a μ Y v)
    (h : ¬ ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    ∃ n, 0 < denseSeq ℝ≥0 n ∧ 0 < P {ω | X (denseSeq ℝ≥0 n) ω ≠ Y (denseSeq ℝ≥0 n) ω} := by
  by_contra! h0
  have he (n : ℕ) : ∀ᵐ ω ∂P, X (denseSeq ℝ≥0 n) ω = Y (denseSeq ℝ≥0 n) ω := by
    rcases eq_or_lt_of_le (show 0 ≤ denseSeq ℝ≥0 n from bot_le) with hn|hn
    · rw [← hn]
      filter_upwards [hx.initial,hy.initial] with _ e f using e.trans f.symm
    exact ae_iff.mpr (le_bot_iff.mp (h0 n hn))
  apply h
  filter_upwards [hx.cadlag,hy.cadlag,ae_all_iff.mpr he] with ω hX hY hω t
  exact FiniteMeasure.toMeasure_injective (le_antisymm
    (dense_order hX hY (fun n => (congrArg FiniteMeasure.toMeasure (hω n)).le) t)
    (dense_order hY hX (fun n => (congrArg FiniteMeasure.toMeasure (hω n)).ge) t))

variable {I : Type} [Countable I] {M : I → FiniteMeasure ℝ}
    {A : I → Paths.Process Ω} {C : I → Paths.Process Λ} {w : I → Paths.Field Ω}
    {b : I → Paths.Field Λ}

/-- This dichotomy quantifies over the supplied paths. If they fail the
order assertion then some supplied path differs with positive probability
from the ordered construction on its own driver and with its own start. -/
theorem ordered_or_different [IsProbabilityMeasure Q] (hr : Retains P F Q G p)
    (ha : ∀ i, Paths.WeakData P F a (M i) (A i) (w i))
    (hc : ∀ i, Paths.WeakData Q G a (M i) (C i) (b i))
    (ho : ∀ᵐ z ∂Q, OrderedPaths M C z) :
    (∀ᵐ ω ∂P, OrderedPaths M A ω) ∨
      ∃ i n, 0 < denseSeq ℝ≥0 n ∧
        0 < Q {z | A i (denseSeq ℝ≥0 n) (p z) ≠ C i (denseSeq ℝ≥0 n) z} := by
  by_cases h : ∀ i, ∀ᵐ z ∂Q, ∀ t, A i t (p z) = C i t z
  · left
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hle : (M i).toMeasure ≤ (M j).toMeasure
    · have hh := reflect_order hr.law (ha i) (ha j) (by
        filter_upwards [ho,h i,h j] with z hz hi hj t
        unfold process
        rw [hi,hj]
        exact hz i j hle t)
      exact hh.mono fun _ hω _ => hω
    exact Eventually.of_forall fun _ he => (hle he).elim
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Or.inr ⟨i,difference_at_time (hr.weak (ha i)) (hc i) hi⟩

end SHEClosed.Actual.Inclusion
