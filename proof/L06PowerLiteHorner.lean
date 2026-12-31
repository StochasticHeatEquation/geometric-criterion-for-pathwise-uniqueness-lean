import L06PowerLiteFloor
noncomputable section
namespace L18Link19.Direct.L06PowerLite
open Joint104.Literal Joint104.Literal.Fixed Joint104.Literal.Catalogue
open Unified.Theory07
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
attribute [local irreducible] S Trans.expTerms Trans.squares
theorem expTerms_floor {y : I} {x : ℝ} (hy : Mem y x)
    (hyn : 0 ≤ y.lo) (n : ℕ) (hn : n ≤ 42) : S ≤ (Trans.expTerms y n).lo := by
  induction n with
  | zero => rw [Trans.expTerms.eq_1,one_lo]
  | succ n ih =>
    have hlt : n < 42 := hn
    have hp := ih hlt.le
    have hold := old_exp_terms hy n (42-n) (by omega)
    have hoo : (Trans.expTerms y n).lo ≤ (Trans.expTerms y n).hi := Grid.Fixed.ordered hold
    have hyo : y.lo ≤ y.hi := Grid.Fixed.ordered hy
    have hm := mul_nonneg_lo hyn hyo (scale_positive.le.trans hp) hoo
    have hd := div_nonneg_lo hm (show 0 ≤ (42-(n:ℤ)) by omega)
    rw [Trans.expTerms.eq_2]
    change S ≤ one.lo + (divInt (mul y (Trans.expTerms y n)) (42-(n:ℤ))).lo
    rw [one_lo]
    exact le_add_of_nonneg_right hd
theorem squares_floor {a : I} {x : ℝ} (h : Mem a (Real.exp x))
    (ha : S ≤ a.lo) (n : ℕ) : S ≤ (Trans.squares a n).lo := by
  induction n with
  | zero => rw [Trans.squares.eq_1]; exact ha
  | succ n ih =>
    have ho : (Trans.squares a n).lo ≤ (Trans.squares a n).hi :=
      Grid.Fixed.ordered (squares_real h n)
    rw [Trans.squares.eq_2]
    exact square_floor ih ho
#print axioms expTerms_floor
#print axioms squares_floor
end L18Link19.Direct.L06PowerLite
