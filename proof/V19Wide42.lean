import V19Fast42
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

theorem bound42 {u : I} {lo hi : ℕ} {x : ℝ} (l : u.lo = lo) (r : u.hi = hi)
    (h : Band lo hi x) : Holds u x := by
  have e : toGrid u = (⟨lo,hi⟩ : Unified.Theory07.Grid.Interval) := by
    unfold Old104Adapter.toI
    rw [l,r]
  rw [Holds,e]
  exact band_int h

theorem wide_terms (fast : Fast42) (n : ℕ) :
    Holds (fastTerms (↑(redLo n)) 42) (Unified.Theory07.Grid.Series.series
      ((n:ℝ)/Fixed.S/2^(halves n)) 0 42) :=
  bound42 (fast (redLo n)).1 (fast (redLo n)).2 (exp_poly (CertDown.red true n) 42 0 rfl)

theorem halves_eq (n : ℕ) : Trans.halvings n = halves n := by
  unfold Trans.halvings
  rw [Int.toNat_natCast]
  rfl

theorem red_actual (n : ℕ) : (n:ℤ)/2^(Trans.halvings n) = ↑(redLo n) := by
  rw [redLo,Nat.shiftRight_eq_div_pow,Int.natCast_ediv,Int.natCast_pow]
  rw [halves_eq]
  rfl


theorem square_pos {a : I} {x : ℝ}
    (hu : Holds a (Real.exp x)) (h : Fixed.S ≤ a.lo) (j : ℕ) :
    Fixed.S ≤ (Trans.squares a j).lo := by
    induction j with
    | zero => exact h
    | succ j ih =>
      have o : (Trans.squares a j).lo ≤ (Trans.squares a j).hi :=
        Unified.Theory07.Grid.Fixed.ordered (squares_real hu j)
      have p := ih.trans o
      have hs : 0 < Fixed.S := by decide
      rw [Trans.squares,Joint104.Literal.Catalogue.square,Fixed.mul]
      apply (Int.le_ediv_iff_mul_le hs).mpr
      exact le_min (le_min (mul_self_le_mul_self hs.le ih) (mul_le_mul ih p hs.le (hs.le.trans ih)))
        (le_min (mul_le_mul p ih hs.le (hs.le.trans p)) (mul_self_le_mul_self hs.le p))

#print axioms wide_terms
end V19Receipt
