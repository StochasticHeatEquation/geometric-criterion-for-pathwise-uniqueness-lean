import Unified.Local19.WeightedTest
import Unified.Theory03.AtomicWeights
import Unified.Theory08.ZoomScale

/-! v8 zoom-boundary-hits-proof, lines 46–72. Unit atoms are prescribed
in physical coordinates at time 1-b. The neighbourhood is in zoom coordinates. -/
open MeasureTheory Set Filter SheTheorem
open scoped ContDiff Topology

namespace Unified.Local19
open Unified.Theory03.Forward Unified.Theory08.ZoomHeat
local notation "FM" => FiniteMeasure ℝ

/-- The same measurable neighbourhood controls all the point readings and
the full error sum. The window scale belongs to the pairing identity, so the
survival constant D multiplies the zoom reading directly. -/
theorem atomic_weighted_neighbourhood {ι : Type*} [Fintype ι] [Nonempty ι]
    {x l u : ι → ℝ} {η : FM} (hη : η.toMeasure = ∑ i, Measure.dirac (x i))
    {b k γ c C D R : ℝ} (hb : 0 < b) (hg : γ < 1)
    (hs : ∑ i, (C * Real.exp (-c * (HeatStart.evolve η b (x i) / b^k) ^ (1-γ)) +
        ∑ j, D * b^(-k-1/2) * gapPair η b (gapWindow (l i) (u i) R b j)) < 1/4)
    {n : ℕ} (e : AtomicIndex l u b ≃ Fin n) (f : Fin n → ℝ → ℝ)
    (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (tail : ∀ a, Tendsto (fun y => |f a y| / heatKernel 128 y) (cocompact ℝ) (𝓝 0))
    (point : ∀ i, Gaussian.pair (state η b k 0) (f (e (.inl i))) =
      b ^ (-k) * HeatStart.evolve η b (x i))
    (window : ∀ i j, Gaussian.pair (state η b k 0) (f (e (.inr ⟨i,j⟩))) =
      b ^ (-k-1/2) * gapPair η b (gapWindow (l i) (u i) R b j)) :
    let π := state η b k 0
    π ≠ 0 ∧ ∃ (g : Fin n → ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ (∀ a, Gaussian.IsTest (g a)) ∧
      let O : Set FM := {μ |
        |Gaussian.pair μ (heatKernel 128) - Gaussian.pair π (heatKernel 128)| < δ ∧
        ∀ a, |Gaussian.pair μ (g a) - Gaussian.pair π (g a)| < δ}
      MeasurableSet O ∧ π ∈ O ∧ ∀ μ ∈ O,
        Gaussian.pair μ (heatKernel 128) < Gaussian.pair π (heatKernel 128) + 1 ∧
        (∀ i, 0 < Gaussian.pair μ (f (e (.inl i)))) ∧
        ∑ i, (C * Real.exp (-c * Gaussian.pair μ (f (e (.inl i))) ^ (1-γ)) +
          ∑ j : Fin (gapCount (l i) (u i) b),
            D * Gaussian.pair μ (f (e (.inr ⟨i,j⟩)))) < 1/2 := by
  let π := state η b k 0
  let v := atomicReads x l u b k R η
  let t (a : Fin n) := Gaussian.pair π (f a)
  have hv (i : ι) : 0 < v (.inl i) :=
    div_pos ((heatKernel_pos hb 0).trans_le (atom_self hη b i)) (Real.rpow_pos_of_pos hb k)
  have ht (i : ι) : t (e (.inl i)) = v (.inl i) := by
    change Gaussian.pair (state η b k 0) _ = HeatStart.evolve η b (x i) / b ^ k
    rw [point, Real.rpow_neg hb.le, div_eq_mul_inv, mul_comm]
  have hπ : π ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hpos := (hv i).trans_eq (ht i).symm
    intro he
    simp [t, he, Gaussian.pair] at hpos
  have hcost : atomicError l u b k γ c C D v < 1/4 := by
    unfold v
    rw [atomic_error_eq]
    exact hs
  obtain ⟨err, hcont, hsmall, hgood⟩ :=
    atomic_weighted_budget e hb hg hv hcost t ht window
  obtain ⟨g, δ, hδ, hδ₁, htest, hmeas, hmem, hnear⟩ :=
    weighted_test_neighbourhood ⟨π, hπ⟩ f hf tail err hcont hsmall
  refine ⟨hπ, g, δ, hδ, hδ₁, htest, hmeas, hmem, ?_⟩
  intro μ hμ
  obtain ⟨hw, herr⟩ := hnear μ hμ
  exact ⟨hw, hgood (fun a => Gaussian.pair μ (f a)) herr⟩

end Unified.Local19
