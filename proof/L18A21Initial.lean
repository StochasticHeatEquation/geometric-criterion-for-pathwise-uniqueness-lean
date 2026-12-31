import L18A21Mask

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 1024

structure Caps : Prop where
  exp : 2/Real.exp 1 ≤ ((divide (point 2) expOne).hi:ℝ)/2^224
  pi : 1/π ≤ ((divide one piGrid).hi:ℝ)/2^224
  phi : 1/phiZero ≤ ((divide one normal).hi:ℝ)/2^224

theorem initial (c : Caps) (q p : ℝ) (k : ℕ) (hk : k < 34) :
    HasRow q p (coefficient k) := by
  by_cases lo : k < 18
  · exact negative_choice q p k lo
  have hi : 18 ≤ k := by omega
  interval_cases k
  · apply by_expand Rule.c
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 6 (by decide),scaled_bit j 0 (by decide)]
    exact le_rfl
  · apply by_expand Rule.rc
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 7 (by decide),scaled_bit j 1 (by decide)]
    exact le_rfl
  · apply by_expand Rule.v
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 8 (by decide),scaled_bit j 1 (by decide)]
    exact le_rfl
  · apply by_expand Rule.g
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 9 (by decide),scaled_bit j 0 (by decide)]
    exact le_rfl
  · apply by_expand Rule.rg
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 10 (by decide),scaled_bit j 1 (by decide)]
    exact le_rfl
  · apply by_expand Rule.tcap
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 11 (by decide)]
    apply sub_le_sub_left
    exact upper_bit j 0 _ _ c.exp
  · apply by_expand Rule.h
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 12 (by decide),scaled_bit j 1 (by decide)]
    exact le_rfl
  · apply by_expand Rule.u
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 14 (by decide)]
    apply sub_le_sub_left
    exact upper_bit j 0 _ _ c.pi
  · apply by_expand Rule.bq
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 13 (by decide),scaled_bit j 15 (by decide)]
    exact le_rfl
  · apply by_expand Rule.rb
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 2 (by decide),scaled_bit j 13 (by decide)]
    exact le_rfl
  · apply by_expand Rule.zg
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 16 (by decide),scaled_bit j 9 (by decide)]
    exact le_rfl
  · apply by_expand Rule.zt
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 16 (by decide),scaled_bit j 11 (by decide)]
    exact le_rfl
  · apply by_expand Rule.zcap
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 16 (by decide),scaled_quarter]
    exact le_rfl
  · apply by_expand Rule.g2
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 17 (by decide),scaled_bit j 9 (by decide),scaled_bit j 16 (by decide)]
    exact le_rfl
  · apply by_expand Rule.c2
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 18 (by decide),scaled_bit j 6 (by decide)]
    exact le_rfl
  · apply by_expand Rule.qcap
    intro j
    simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      sub_div, add_div, mul_div_assoc]
    rw [scaled_bit j 15 (by decide),scaled_bit j 1 (by decide)]
    apply sub_le_sub_left
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    exact upper_bit j 5 _ _ c.phi

#print axioms initial
end L18Link19.Direct
end
