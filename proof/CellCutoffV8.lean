import Unified.Theory11.Existence

/-! V8 cell-cutoff-order-proof, statement 9be1ea636d6895eada8de0840780279ac25ba2f54dc7f390f36138b3faca9c84.
    The coefficient, lattice and jump law are exactly those of Theory11.Flow.
    No noise, compensation identity, prescribed trajectory or extra order is required. -/

noncomputable section
open Set
namespace Unified.Theory11.V8Cell

/-- All initial states use a common list, with ties resolved in list order.
The conclusion includes existence for each start, uniqueness on the closed
horizon, comparison of every pair, and positivity for either trajectory. -/
theorem cell_cutoff_order_full {D : Finset ℤ} (P : Model D)
    {c s t : ℝ} (hc : 0 ≤ c) (ms : List (Mark D)) (ht : Ordered t ms s) :
    (∀ a : State D, ∃ x, Follows P c t x ms s a ∧
      ∀ y, Follows P c t y ms s a → EqOn y x (Icc s t)) ∧
    (∀ a b : State D, ∀ x y, Follows P c t x ms s a → Follows P c t y ms s b →
      ∀ u ∈ Icc s t, (a ≤ b → x u ≤ y u) ∧
        (0 ≤ a → 0 ≤ x u) ∧ (0 ≤ b → 0 ≤ y u)) := by
  constructor
  · intro a
    obtain ⟨x, hx⟩ := follows_exists P c a ht
    exact ⟨x, hx, fun _ hy => path_unique hc hy hx⟩
  · intro a b x y hx hy u hu
    exact ⟨fun hab => follows_order hc hx hy hab u hu,
      fun ha => follows_order hc (follows_zero hx) hx ha u hu,
      fun hb => follows_order hc (follows_zero hy) hy hb u hu⟩

end Unified.Theory11.V8Cell
