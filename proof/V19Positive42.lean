import V19Wide42
noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 2800
set_option maxHeartbeats 510000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

open Unified.Theory07.Grid.Lanes
theorem positive_actual (fast : Fast42) (n : ℕ) :
    Holds (positiveExp n) (Real.exp ((n:ℝ)/Fixed.S)) ∧ Fixed.S ≤ (positiveExp n).lo := by
  let a := Fixed.add (fastTerms (↑(redLo n)) 42) ⟨0,1⟩
  have e := halves_eq n
  have d := small_positive (Int.natCast_nonneg n)
  rw [e,Int.cast_natCast] at d
  have u : Holds a (Real.exp ((n:ℝ)/Fixed.S/2^halves n)) :=
    (wide_terms fast n).eps (Unified.Theory07.Grid.Series.taylor_tail d.1 d.2)
  have m : Fixed.S ≤ a.lo := by
    have p : unit ≤ seriesN false (redLo n) 42 := by
      rw [show (42:ℕ)=41+1 by rfl,seriesN]
      exact Nat.le_add_right _ _
    change _ ≤ (fastTerms (redLo n) 42).lo + 0
    rw [add_zero,(fast (redLo n)).1]
    exact Int.ofNat_le.mpr p
  have lower := square_pos u m
  have g := squares_real u (halves n)
  rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^halves n ≠ 0)] at g
  unfold positiveExp
  dsimp only
  rw [red_actual,e]
  exact ⟨g, lower _⟩

#print axioms positive_actual
end V19Receipt
