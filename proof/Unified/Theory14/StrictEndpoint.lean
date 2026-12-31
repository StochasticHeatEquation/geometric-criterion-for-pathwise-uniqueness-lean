import Unified.Theory14.StrictRadius
import Unified.Theory14.StrictMany

/-! Explicit interface to the preceding conditional-visits proof.
The outer cover is independent of the countable list of inner candidates. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace Unified.Theory14.StrictVisits

variable {Ω : Type*} {Γ : Ω → Set ℝ}
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {I : (n : ℕ) → ι n → Set ℝ}

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b r C D : ℝ} {H : Set Ω} {F : Filtration ℕ m} {A : ℕ → ℕ → Set Ω} {c : ℕ → ℝ}

theorem strict_radius_of_visits (hb : b ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Icc (Real.sqrt b) 1)
    (ha : ∀ i k, MeasurableSet[F i] (A i k))
    (hv : ∀ j, PastVersion P F (many Γ j)) (hc : ∀ j, 0 < c j)
    (lower : ∀ i k j, ∀ᵐ ω ∂P, ω ∈ A i k → c j ≤ P[flag (many Γ j) | F i] ω)
    (hp : 0 < P H)
    (visit : ∀ᵐ ω ∂P, ω ∈ H → ∃ᶠ i in atTop, ∃ k, ω ∈ A i k)
    (covers : ∀ n, Icc (-2) 2 ⊆ ⋃ j, I n j)
    (shrinks : Tendsto (fun n => mesh (I n)) atTop (𝓝 0))
    (hm : ∀ n j, MeasurableSet (cellHit Γ (I n j)))
    (bound : ∀ n, (∫ ω, (hitCount Γ (I n) ω : ℝ) ∂P) ≤
      C * b ^ (-(n : ℝ) / 2) * r ^ n) : Real.sqrt b < r := by
  refine strict_radius hb hr covers shrinks hm hp ?_ bound
  filter_upwards [conditional_hits_of_infinite ha hv hc lower,visit] with ω hw h hω
  exact infinite_iff.mpr (hw (Nat.frequently_atTop_iff_infinite.mp (h hω)))

/-- Version for the concrete outer windows with a common one-cell bound.
The cover and its size are inputs, not derived from the inner cover. -/
theorem strict_radius_of_cells (hb : b ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Icc (Real.sqrt b) 1)
    (hp : 0 < P H)
    (hi : ∀ᵐ ω ∂P, ω ∈ H → (Γ ω ∩ Ioo (-2) 2).Infinite)
    (x : (n : ℕ) → ι n → ℝ)
    (windows : ∀ n j, I n j = Ioo (x n j - Real.sqrt (b ^ n)) (x n j + Real.sqrt (b ^ n)))
    (covers : ∀ n, Icc (-2) 2 ⊆ ⋃ j, I n j)
    (hm : ∀ n j, MeasurableSet (cellHit Γ (I n j)))
    (size : ∀ n, (Fintype.card (ι n) : ℝ) ≤ C * b ^ (-(n : ℝ) / 2))
    (hd : 0 ≤ D)
    (one : ∀ n j, P.real (cellHit Γ (I n j)) ≤ D * r ^ n) : Real.sqrt b < r := by
  refine strict_radius hb hr covers ?_ hm hp hi
    (expectation_bound hm ((Real.sqrt_nonneg b).trans hr.1) hd size one)
  have he := funext fun n => funext (windows n)
  rw [he]
  exact window_mesh hb x

end Unified.Theory14.StrictVisits
