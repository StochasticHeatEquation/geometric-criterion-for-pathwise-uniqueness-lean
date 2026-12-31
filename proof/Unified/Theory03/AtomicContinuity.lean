import Unified.Theory03.AtomicCoordinates

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory03.Forward

variable {ι : Type*} [Fintype ι] {x l u : ι → ℝ} {η : FiniteMeasure ℝ}
    {b k γ c C D R ρ : ℝ}

/-- For any fixed witness of the short-time estimate, keep that exact
lag, the corresponding dependent cover and its enlargement radius. -/
theorem atomic_error_for_b (hb : 0 < b) (hg : γ < 1)
    (hp : ∀ i, 0 < HeatStart.evolve η b (x i))
    (hs : ∑ i, (C * Real.exp (-c * (HeatStart.evolve η b (x i) / b^k) ^ (1-γ)) +
        ∑ j, D * b^(-k-1/2) * gapPair η b (gapWindow (l i) (u i) R b j)) < 1/4) :
    let v := atomicReads x l u b k R η
    let E := atomicError l u b k γ c C D
    ContinuousAt E v ∧ E v < 1/4 ∧ (∀ i, 0 < v (.inl i)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ w : AtomicIndex l u b → ℝ,
        (∀ a, |w a - v a| < δ) → (∀ i, 0 < w (.inl i)) ∧ E w < 1/2 := by
  have hv : ∀ i, 0 < atomicReads x l u b k R η (.inl i) :=
    fun i => div_pos (hp i) (Real.rpow_pos_of_pos hb k)
  have he : atomicError l u b k γ c C D (atomicReads x l u b k R η) < 1/4 := by
    rw [atomic_error_eq]
    exact hs
  exact ⟨(continuous_atomicError hg).continuousAt, he, hv, atomic_tolerance hg hv he⟩

/-- Physical target, with the same b, gap and constants as in atomic_gap_decay.
No positivity, smallness or continuity assumption on the read vector is needed. -/
theorem atomic_error_continuity (hη : η.toMeasure = ∑ i, Measure.dirac (x i))
    (hρ : 0 < ρ) (hlu : ∀ i, l i < u i)
    (hj : ∀ i, ∀ z ∈ Ioo (l i) (u i), ∀ a, ρ ≤ |x a-z|)
    (hk : 0 < k) (hg : γ < 1) (hc : 0 < c) (C : ℝ) (hD : 0 ≤ D) (R : ℝ) :
    ∃ b ∈ Ioo (0:ℝ) (1/16),
      (∀ i j, ∀ y ∈ gapWindow (l i) (u i) R b j, ∀ a, ρ/2 ≤ |x a-y|) ∧
      let v := atomicReads x l u b k R η
      let E := atomicError l u b k γ c C D
      ContinuousAt E v ∧ E v < 1/4 ∧ (∀ i, 0 < v (.inl i)) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ w : AtomicIndex l u b → ℝ,
          (∀ a, |w a - v a| < δ) → (∀ i, 0 < w (.inl i)) ∧ E w < 1/2 := by
  obtain ⟨b,hb,hp,hd,hs⟩ := (atomic_gap_decay hη hρ hlu hj hk hg hc C hD R).2.2
  exact ⟨b,hb,hd,atomic_error_for_b hb.1 hg hp hs⟩

#check atomic_error_for_b
#print axioms atomic_error_for_b
#check atomic_error_continuity
#print axioms atomic_error_continuity
end Unified.Theory03.Forward
