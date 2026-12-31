import OldAngleLift
import L18A21Initial

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 180000
set_option exponentiation.threshold 1024

open L29Grid.OldAngleSemantic.OldCacheLift
open Unified.Theory07.Grid (inside)
def Mem (a : I) (x : ℝ) : Prop := inside (lift a) x

theorem lower_real {a : I} {x : ℝ} (h : Mem a x) : (a.lo:ℝ)/2^224 ≤ x := h.1

theorem point_ok (z : ℤ) : Mem (point z) (z:ℝ) := by
  rw [Mem,lift_point]
  exact Grid.Fixed.point_mem z
theorem one_ok : Mem one 1 := by simpa only [one,Int.cast_one] using point_ok 1
theorem two_ok : Mem (point 2) 2 := by simpa only [Int.cast_ofNat] using point_ok 2

theorem Mem.add {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) :
    Mem (Fixed.add a b) (x+y) := by
  rw [Mem,lift_add]
  exact Grid.Fixed.add_mem (a:=lift a) (b:=lift b) ha hb
theorem Mem.neg {a : I} {x : ℝ} (ha : Mem a x) :
    Mem (Fixed.neg a) (-x) := by
  rw [Mem,lift_neg]
  exact Grid.Fixed.neg_mem (a:=lift a) ha
theorem Mem.sub {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) :
    Mem (Fixed.add a (Fixed.neg b)) (x-y) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg
theorem Mem.mul {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) :
    Mem (Fixed.mul a b) (x*y) := by
  rw [Mem,lift_mul]
  exact Grid.Fixed.mul_mem (a:=lift a) (b:=lift b) ha hb
theorem Mem.quot {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) (h : 0 < b.lo) :
    Mem (divide a b) (x/y) := by
  rw [Mem,lift_divide]
  exact Grid.Fixed.divide_mem (a:=lift a) (b:=lift b) ha hb h
theorem Mem.int {a : I} {x : ℝ} (ha : Mem a x) {d : ℤ} (h : 0 < d) :
    Mem (divInt a d) (x/(d:ℝ)) := by
  rw [Mem,lift_divInt]
  exact Grid.Fixed.divInt_mem (a:=lift a) (k:=d) ha h

#print axioms lower_real
#print axioms point_ok
#print axioms one_ok
#print axioms two_ok
#print axioms Mem.add
#print axioms Mem.neg
#print axioms Mem.sub
#print axioms Mem.mul
#print axioms Mem.quot
#print axioms Mem.int
end L18Link19.Direct
end
