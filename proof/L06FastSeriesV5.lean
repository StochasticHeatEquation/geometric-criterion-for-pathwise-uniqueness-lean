import L06FastBaseV3
import L06FastOldRules
import L06FastOrdRulesV2
noncomputable section
namespace V19Receipt.L06Fast
open Joint104.Literal Joint104.Literal.Upstream
open Unified.Theory07.Grid.Lanes
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
attribute [local irreducible] fastTerms seriesN Fixed.S unit
theorem low (y n : ℕ) (h : n ≤ 42) :
    (fastTerms (y:ℤ) n).lo = (seriesN false y n : ℤ) := by
  induction n with
  | zero => rw [oldLo_zero,ord_zero,unit_cast]
  | succ n ih =>
    have hn : n < 42 := h
    have e : (42-(n:ℤ)) = ↑(42-n:ℕ) := by omega
    rw [oldLo_succ,ordLo_succ,ih hn.le,e,fast_step_lo,unit_cast]
theorem high (y n : ℕ) (h : n ≤ 42) :
    (fastTerms (y:ℤ) n).hi = (seriesN true (y+1) n : ℤ) := by
  induction n with
  | zero => rw [oldHi_zero,ord_zero,unit_cast]
  | succ n ih =>
    have hn : n < 42 := h
    have e : (42-(n:ℤ)) = ↑(42-n:ℕ) := by omega
    rw [oldHi_succ,ordHi_succ,ih hn.le,e,fast_step_hi _ _ _ (Nat.sub_pos_of_lt hn),unit_cast]
theorem fast_series (y n : ℕ) (h : n ≤ 42) :
    (fastTerms y n).lo = (seriesN false y n:ℤ) ∧
    (fastTerms y n).hi = (seriesN true (y+1) n:ℤ) :=
  ⟨low y n h, high y n h⟩
#print axioms low
#print axioms high
#print axioms fast_series
end V19Receipt.L06Fast
