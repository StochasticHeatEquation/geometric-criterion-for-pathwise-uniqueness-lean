import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Unified.Theory06.Curve

/-! Real semantics of the integer residual tests.  No assumptions on the sign
of the slope on a finite interval.  The denominator zero marks infinity. -/
noncomputable section
namespace Unified.Theory06
open Finset

abbrev Row := ℕ → ℝ
def dot (a y : Row) := ∑ i ∈ range 19, a i * y i

structure Bounds (y : Row) : Prop where
  one : y 0 = 1
  pos : ∀ i < 19, 0 ≤ y i
  small : ∀ i ∈ [6,9,11,14,16,17,18], y i ≤ 1
  mid : ∀ i ∈ [7,8,10,12], y i ≤ y 1
  large : ∀ i ∈ [2,13,15], y i ≤ y 1 + 3*y 5

def excess (h : Row) := max (h 2) 0 + max (h 13) 0 + max (h 15) 0
def intercept (h : Row) := h 0 + max (h 6) 0 + max (h 9) 0 + max (h 11) 0 +
    max (h 14) 0 + max (h 16) 0 + max (h 17) 0 + max (h 18) 0
def slope (h : Row) := h 1 + excess h + max (h 7) 0 + max (h 8) 0 +
    max (h 10) 0 + max (h 12) 0

private theorem cap {x c : ℝ} (a : ℝ) (hx : 0 ≤ x) (hc : x ≤ c) :
    a*x ≤ max a 0*c :=
  (mul_le_mul_of_nonneg_right (le_max_left a 0) hx).trans
    (mul_le_mul_of_nonneg_left hc (le_max_right a 0))

set_option maxHeartbeats 1000000 in
theorem residual_bound {y : Row} (hy : Bounds y) (h : Row)
    (h3 : h 3 ≤ 0) (h4 : h 4 ≤ 0) (h5 : h 5 + 3*excess h ≤ 0) :
    dot h y ≤ intercept h + slope h * y 1 := by
  have H3 := mul_nonpos_of_nonpos_of_nonneg h3 (hy.pos 3 (by decide))
  have H4 := mul_nonpos_of_nonpos_of_nonneg h4 (hy.pos 4 (by decide))
  have H5 := mul_nonpos_of_nonpos_of_nonneg h5 (hy.pos 5 (by decide))
  unfold excess at H5
  simp only [dot, sum_range_succ, sum_range_zero, hy.one, intercept, slope, excess]
  linarith only [H3, H4, H5,
    cap (h 2) (hy.pos 2 (by decide)) (hy.large 2 (by decide)),
    cap (h 6) (hy.pos 6 (by decide)) (hy.small 6 (by decide)),
    cap (h 7) (hy.pos 7 (by decide)) (hy.mid 7 (by decide)),
    cap (h 8) (hy.pos 8 (by decide)) (hy.mid 8 (by decide)),
    cap (h 9) (hy.pos 9 (by decide)) (hy.small 9 (by decide)),
    cap (h 10) (hy.pos 10 (by decide)) (hy.mid 10 (by decide)),
    cap (h 11) (hy.pos 11 (by decide)) (hy.small 11 (by decide)),
    cap (h 12) (hy.pos 12 (by decide)) (hy.mid 12 (by decide)),
    cap (h 13) (hy.pos 13 (by decide)) (hy.large 13 (by decide)),
    cap (h 14) (hy.pos 14 (by decide)) (hy.small 14 (by decide)),
    cap (h 15) (hy.pos 15 (by decide)) (hy.large 15 (by decide)),
    cap (h 16) (hy.pos 16 (by decide)) (hy.small 16 (by decide)),
    cap (h 17) (hy.pos 17 (by decide)) (hy.small 17 (by decide)),
    cap (h 18) (hy.pos 18 (by decide)) (hy.small 18 (by decide))]

/-- Cleared endpoint tests, with the same coordinates as Literal.Affine. -/
def Endpoints (h : Row) (a b c d : ℕ) : Prop :=
  h 3 ≤ 0 ∧ h 4 ≤ 0 ∧ h 5 + 3*excess h ≤ 0 ∧
  intercept h * b + slope h * a ≤ 0 ∧
  (if d = 0 then slope h ≤ 0 else intercept h * d + slope h * c ≤ 0)

theorem between {A D r : ℝ} {a b c d : ℕ} (hb : 0 < b)
    (lo : (a:ℝ) ≤ r*b) (hi : d = 0 ∨ r*d ≤ (c:ℝ))
    (hl : A*b + D*a ≤ 0) (hr : if d = 0 then D ≤ 0 else A*d + D*c ≤ 0) :
    A + D*r ≤ 0 := by
  by_cases h : D ≤ 0
  · apply le_of_mul_le_mul_right _ (show (0:ℝ) < b by exact_mod_cast hb)
    linarith only [hl, mul_le_mul_of_nonpos_left lo h]
  · have hd : d ≠ 0 := by
      intro e
      rw [ite_eq_left e] at hr
      exact h hr
    rw [ite_eq_right hd] at hr
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by exact_mod_cast Nat.pos_of_ne_zero hd)
    linarith only [hr, mul_le_mul_of_nonneg_left (hi.resolve_left hd) (le_of_not_ge h)]

/-- Each event can have its own list of rows and repeated row references. -/
def delta (z : Row) {k : ℕ} (w : Fin k → ℕ) (M : Fin k → Row) : Row :=
  fun i => 2^43 * z i - ∑ j, (w j : ℝ) * M j i

theorem weighted {z y : Row} {k : ℕ} (w : Fin k → ℕ) (M : Fin k → Row)
    (hm : ∀ j, dot (M j) y ≤ 0) : 2^43 * dot z y ≤ dot (delta z w M) y := by
  have h : (∑ j, (w j : ℝ) * dot (M j) y) ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hm j)
  simp only [dot, mul_sum] at h
  rw [sum_comm] at h
  simp only [dot, delta, sub_mul, sum_sub_distrib, sum_mul, mul_assoc, mul_sum]
  exact (le_sub_self_iff _).mpr h

/-- A dual event may use support rows valid only inside its own tier. -/
structure Event (z y : Row) (a b c d : ℕ) where
  k : ℕ
  w : Fin k → ℕ
  M : Fin k → Row
  valid : (a:ℝ) ≤ y 1*b → (d = 0 ∨ y 1*d ≤ (c:ℝ)) → ∀ j, dot (M j) y ≤ 0
  test : Endpoints (delta z w M) a b c d

theorem Event.sound {z y : Row} {a b c d : ℕ} (e : Event z y a b c d)
    (hy : Bounds y) (hb : 0 < b) (lo : (a:ℝ) ≤ y 1*b)
    (hi : d = 0 ∨ y 1*d ≤ (c:ℝ)) : dot z y ≤ 0 := by
  obtain ⟨h3,h4,h5,hl,hr⟩ := e.test
  have h := (weighted e.w e.M (e.valid lo hi)).trans
    ((residual_bound hy _ h3 h4 h5).trans (between hb lo hi hl hr))
  exact nonpos_of_mul_nonpos_right h (by norm_num)

/-- Like Stream.Covers, adjacent endpoints need only agree by cross multiplication. -/
inductive Chain (z y : Row) : ℕ → ℕ → Prop where
  | stop (u) : Chain z y u 0
  | step {u v a b c d : ℕ} (hv : 0 < v) (hb : 0 < b) (eq : a*v = u*b)
      (ord : if d = 0 then c = 0 else a*d < c*b)
      (e : Event z y a b c d) (rest : Chain z y c d) : Chain z y u v

theorem Chain.sound {z y : Row} {u v : ℕ} (chain : Chain z y u v)
    (hy : Bounds y) (hv : 0 < v) (lo : (u:ℝ) ≤ y 1*v) : dot z y ≤ 0 := by
  induction chain with
  | stop => omega
  | @step u v a b c d hv' hb eq _ e _ ih =>
    have ha : (a:ℝ) ≤ y 1*b := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < v by exact_mod_cast hv')
      have he : (a:ℝ)*v = (u:ℝ)*b := by exact_mod_cast eq
      rw [he]
      exact (mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg b)).trans_eq (by ring)
    by_cases h : d = 0 ∨ y 1*d ≤ (c:ℝ)
    · exact e.sound hy hb ha h
    exact ih (Nat.pos_of_ne_zero (fun e => h (.inl e))) (le_of_not_ge (fun e => h (.inr e)))

theorem allTiers {z y : Row} (hy : Bounds y) (ch : Chain z y 0 1) : dot z y ≤ 0 :=
  ch.sound hy (by decide) (by simpa using hy.pos 1 (by decide))

#print axioms allTiers
end Unified.Theory06
