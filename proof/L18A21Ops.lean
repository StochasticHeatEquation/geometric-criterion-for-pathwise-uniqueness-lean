import L18A21Historic

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 280000
set_option exponentiation.threshold 1024

open L29Grid.OldAngleSemantic.OldCacheLift
open Unified.Theory07.Grid (inside)
theorem old_taylor {a : I} {x : ℝ} (ha : Mem a x) (n j : ℕ) (hn : j+n=42) :
    Mem (Trans.expTerms a n) (Grid.Series.series x j n) := by
  induction n generalizing j with
  | zero =>
    rw [Trans.expTerms,show Grid.Series.series x j 0 = 1 by
      simp [Grid.Series.series,Nat.factorial_ne_zero]]
    exact one_ok
  | succ n ih =>
    rw [Trans.expTerms,Grid.Series.series_succ]
    have he := (ha.mul (ih (j+1) (by omega))).int (d:=42-(n:ℤ)) (by omega)
    rw [show (42:ℤ)-(n:ℤ) = j+1 by omega, Int.cast_add,Int.cast_natCast,Int.cast_one] at he
    rw [show (42:ℤ)-(n:ℤ) = j+1 by omega]
    exact one_ok.add he

theorem expTerms_mem {a : I} {x : ℝ} (ha : Mem a x) (hl : 0 ≤ x) (hu : x ≤ 1/4) :
    Mem (add (Trans.expTerms a 42) ⟨0,1⟩) (Real.exp x) := by
  have err : Mem ⟨0,1⟩ (Real.exp x - Grid.Series.series x 0 42) := by
    simpa only [Mem,inside,lift,Int.cast_zero,Int.cast_one,zero_div,Grid.Series.eps]
      using Grid.Series.taylor_tail hl hu
  have hx := (old_taylor ha 42 0 rfl).add err
  rw [add_sub_cancel] at hx
  exact hx

theorem old_squares {a : I} {x : ℝ} (ha : Mem a (Real.exp x)) (n : ℕ) :
    Mem (Trans.squares a n) (Real.exp (x*2^n)) := by
  induction n with
  | zero => simpa only [Trans.squares,pow_zero,mul_one] using ha
  | succ n ih =>
    rw [Trans.squares,pow_succ,← mul_assoc,mul_two,Real.exp_add]
    exact ih.mul ih

#print axioms old_taylor
#print axioms expTerms_mem
#print axioms old_squares
end L18Link19.Direct
end
