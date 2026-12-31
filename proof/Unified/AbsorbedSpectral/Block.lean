import Unified.AbsorbedSpectral.Likelihood

noncomputable section
open Filter Set
open scoped Topology
namespace Unified.AbsorbedSpectral

/-- Select a slowly increasing block index. The first finitely many
indices are irrelevant; every subsequent index meets its own threshold. -/
def eligible (B : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  insert 0 ((Finset.range (n+1)).filter fun j => B j ≤ n)

theorem eligible_nonempty (B : ℕ → ℕ) (n : ℕ) : (eligible B n).Nonempty :=
  ⟨0,Finset.mem_insert_self _ _⟩

def block (B : ℕ → ℕ) (n : ℕ) := (eligible B n).max' (eligible_nonempty B n)

theorem block_valid (B : ℕ → ℕ) : ∀ᶠ n in atTop, B (block B n) ≤ n := by
  filter_upwards [eventually_ge_atTop (B 0)] with n hn
  have h := Finset.max'_mem (eligible B n) (eligible_nonempty B n)
  change block B n ∈ eligible B n at h
  rcases Finset.mem_insert.mp h with h|h
  · rwa [h]
  · exact (Finset.mem_filter.mp h).2

theorem block_tendsto (B : ℕ → ℕ) : Tendsto (block B) atTop atTop := by
  rw [tendsto_atTop]
  intro j
  filter_upwards [eventually_ge_atTop (max j (B j))] with n hn
  have hj : j ∈ eligible B n := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((le_max_left _ _).trans hn)),(le_max_right _ _).trans hn⟩
  exact Finset.le_max' _ _ hj

theorem block_monotone (B : ℕ → ℕ) : Monotone (block B) := by
  intro n m hnm
  have h := Finset.max'_mem (eligible B n) (eligible_nonempty B n)
  change block B n ∈ eligible B n at h
  apply Finset.le_max'
  rcases Finset.mem_insert.mp h with h|h
  · rw [h]; exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp
      (Finset.mem_filter.mp h).1).trans_le (Nat.succ_le_succ hnm)),
      (Finset.mem_filter.mp h).2.trans hnm⟩

/-- The original likelihood block selection for any row-wise bound
whose limit is zero; the selected error vanishes and the selected
short-time index diverges. -/
theorem block_error {b : ℕ → ℕ → ℝ} (hb : ∀ j, Tendsto (fun n => b n j) atTop (𝓝 0)) :
    ∃ J : ℕ → ℕ, Monotone J ∧ Tendsto J atTop atTop ∧
      ∀ᶠ n in atTop, b n (J n) ≤ 1/((J n : ℝ)+1) := by
  have he (j : ℕ) : ∀ᶠ n in atTop, b n j ≤ 1/((j:ℝ)+1) :=
    (hb j).eventually (ge_mem_nhds (by positivity : (0:ℝ) < 1/((j:ℝ)+1)))
  choose B hB using fun j => eventually_atTop.1 (he j)
  refine ⟨block B,block_monotone B,block_tendsto B,?_⟩
  filter_upwards [block_valid B] with n hn
  exact hB (block B n) n hn

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.block_error
