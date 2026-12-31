import L18A21Ops

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory07.Grid (inside)
open Unified.Theory07.Grid.Fixed
open L29Grid.OldAngleSemantic.OldCacheLift
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

theorem old_oddTerms {a : I} {x : ℝ} (hx : Mem a x) (n j : ℕ) (hn : n+j=75) :
    Mem (Trans.oddTerms a n) (Grid.Series.horner id x n j) := by
  induction n generalizing j with
  | zero =>
    rw [Trans.oddTerms,Grid.Series.horner]
    simpa only [Int.cast_zero] using point_ok 0
  | succ n ih =>
    rw [Trans.oddTerms,Grid.Series.horner,id_eq,id_eq,Grid.Series.coeff]
    have h := (one_ok.int (d:=2*(74-(n:ℤ))+1) (by omega))
    rw [show 2*(74-(n:ℤ))+1 = 2*(j:ℤ)+1 by omega,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,Int.cast_natCast,Int.cast_one] at h
    rw [show 2*(74-(n:ℤ))+1 = 2*(j:ℤ)+1 by omega]
    rw [mul_comm x]
    exact ((ih (j+1) (by omega)).mul hx).add h

theorem old_logUnit {a : I} {x : ℝ} (hx : Mem a x) (ha : 0 ≤ a.lo)
    (h1 : 1 ≤ x) (h2 : x ≤ 2) : Mem (Trans.logUnit a) (Real.log x) := by
  let z := Fixed.divide (Fixed.add a (Fixed.neg Fixed.one)) (Fixed.add a Fixed.one)
  have hz : Mem z (Grid.Series.ratio x) :=
    (hx.sub one_ok).quot (hx.add one_ok) (by change 0 < a.lo+Fixed.one.lo; exact add_pos_of_nonneg_of_pos ha (by decide))
  have hp := old_oddTerms (hz.mul hz) 75 0 rfl
  rw [← sq (Grid.Series.ratio x)] at hp
  have err : Mem ⟨0,1⟩ (Real.log x-2*Grid.Series.ratio x*
      Grid.Series.horner id (Grid.Series.ratio x ^ 2) 75 0) := by
    simpa only [Mem,inside,lift,Int.cast_zero,Int.cast_one,zero_div,Grid.Series.eps]
      using Grid.Series.tail h1 h2
  have hfin := ((two_ok.mul hz).mul hp).add err
  rw [add_sub_cancel] at hfin
  exact hfin

#print axioms old_oddTerms
#print axioms old_logUnit
end L18Link19.Direct
end
