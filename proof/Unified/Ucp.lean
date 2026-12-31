module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Subsequence estimates in outer probability, without measurability of
the uncountable union over times. -/
public section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace Unified.Stable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The exceptional sets may depend on the required accuracy. -/
theorem outer_diagonal {B : ℕ → ℕ → Set Ω}
    (h : ∀ k, Tendsto (fun n => P (B k n)) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ B k (j k) := by
  have hb (k : ℕ) : ∃ m : ℕ, ∀ n ≥ m, P (B k n) < (1/2:ℝ≥0∞)^k :=
    eventually_atTop.1 ((h k).eventually (gt_mem_nhds (pos_iff_ne_zero.mpr (pow_ne_zero k (by norm_num : (1/2 : ℝ≥0∞) ≠ 0)))))
  choose m hm using hb
  let j := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) (m 0) (fun i v => max (v+1) (m (i+1))) k
  have hj : StrictMono j :=
    strictMono_nat_of_lt_succ fun k => lt_of_lt_of_le (Nat.lt_succ_self (j k)) (le_max_left ..)
  have hle (k : ℕ) : m k ≤ j k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right (j k + 1) (m (k+1))
  refine ⟨j,hj,ae_eventually_notMem ?_⟩
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum
    (f := fun k => P (B k (j k))) (g := fun k => (1/2:ℝ≥0∞)^k)
    (fun k => (hm k _ (hle k)).le))
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (by norm_num)

variable {T : ℝ≥0} {f : ℕ → ℝ≥0 → Ω → ℝ} {g : ℝ≥0 → Ω → ℝ}

theorem ucp_subsequence_one
    (h : Tendsto (fun n => P {ω | ∃ t ≤ T, 1 < |f n t ω - g t ω|}) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ T,
      |f (j k) t ω - g t ω| ≤ 1 := by
  obtain ⟨j,hj,he⟩ := outer_diagonal
    (B := fun _ n => {ω | ∃ t ≤ T, 1 < |f n t ω - g t ω|}) (P := P) (fun _ => h)
  exact ⟨j,hj,he.mono fun _ hω => hω.mono fun _ hk t ht =>
    le_of_not_gt fun hgt => hk ⟨t,ht,hgt⟩⟩

theorem ucp_subsequence
    (h : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |f n t ω - g t ω|}) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ T,
      |f (j k) t ω - g t ω| ≤ (1/2:ℝ)^k := by
  obtain ⟨j,hj,he⟩ := outer_diagonal (P := P)
    (B := fun k n => {ω | ∃ t ≤ T, (1/2:ℝ)^k < |f n t ω - g t ω|})
    (fun _ => h _ (by positivity))
  exact ⟨j,hj,he.mono fun _ hω => hω.mono fun _ hk t ht =>
    le_of_not_gt fun hgt => hk ⟨t,ht,hgt⟩⟩

end Unified.Stable
#print axioms Unified.Stable.ucp_subsequence_one
#print axioms Unified.Stable.ucp_subsequence
