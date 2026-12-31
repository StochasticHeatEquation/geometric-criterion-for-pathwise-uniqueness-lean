import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Theory05
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

structure Interval where
  lo : ℤ
  hi : ℤ

structure Triple (α : Type) where
  a : α
  b : α
  c : α

def unitAt (d : ℕ) : ℝ := 2^d / 2^281
def lower (d : ℕ) (z : ℤ) : ℤ := z * 2^57 / 2^d
def upper (d : ℕ) (z : ℤ) : ℤ := - (-(z * 2^57) / 2^d)
def inside (i : Interval) (x : ℝ) : Prop :=
  (i.lo : ℝ) / 2^224 ≤ x ∧ x ≤ (i.hi : ℝ) / 2^224

def encloses (p : Triple Interval) (x : Triple ℝ) : Prop :=
  inside p.a x.a ∧ inside p.b x.b ∧ inside p.c x.c

def eval (s : ℤ) (x : Triple ℝ) : ℝ := x.a + s * (x.b + s * x.c)
def atShift (d : ℕ) (s : ℤ) (p : Triple Interval) : ℤ :=
  upper d p.a.hi + s * ((if s < 0 then lower d p.b.lo else upper d p.b.hi) +
    s * upper d p.c.hi)

theorem unit_pos (d : ℕ) : 0 < unitAt d := by unfold unitAt; positivity

theorem lower_le (d : ℕ) (z : ℤ) :
    unitAt d * lower d z ≤ (z : ℝ) / 2^224 := by
  have h : lower d z * (2:ℤ)^d ≤ z * 2^57 :=
    Int.ediv_mul_le _ (by positivity)
  have h' : (lower d z : ℝ) * 2^d ≤ (z : ℝ) * 2^57 := by exact_mod_cast h
  calc
    _ = ((lower d z : ℝ) * 2^d) / 2^281 := by unfold unitAt; ring
    _ ≤ ((z : ℝ) * 2^57) / 2^281 := div_le_div_of_nonneg_right h' (by positivity)
    _ = _ := by
      rw [show (281:ℕ) = 224 + 57 by rfl, pow_add, mul_div_mul_right _ _ (by positivity : (2:ℝ)^57 ≠ 0)]

theorem le_upper (d : ℕ) (z : ℤ) :
    (z : ℝ) / 2^224 ≤ unitAt d * upper d z := by
  have h := lower_le d (-z)
  rw [show upper d z = -lower d (-z) by simp [lower, upper]]
  push_cast at *
  linarith

/-- The sign test concerns only the linear term. The quadratic weight stays nonnegative. -/
theorem shift_bound {p x} (h : encloses p x) (d : ℕ) (s : ℤ) :
    eval s x ≤ unitAt d * atShift d s p := by
  have ha := h.1.2.trans (le_upper d p.a.hi)
  have hc := mul_le_mul_of_nonneg_left (h.2.2.2.trans (le_upper d p.c.hi))
    (sq_nonneg (s : ℝ))
  unfold eval atShift
  split
  · next hs =>
      have hb := mul_le_mul_of_nonpos_left ((lower_le d p.b.lo).trans h.2.1.1)
        (show (s : ℝ) ≤ 0 by exact_mod_cast hs.le)
      push_cast
      linarith only [ha, hb, hc]
  · next hs =>
      have hb := mul_le_mul_of_nonneg_left (h.2.1.2.trans (le_upper d p.b.hi))
        (show (0 : ℝ) ≤ s by exact_mod_cast le_of_not_gt hs)
      push_cast
      linarith only [ha, hb, hc]

abbrev Node := Triple Interval × Triple Interval
def value (d : ℕ) (s : ℤ) (p : Node) : ℕ :=
  (max (atShift d s p.1) (atShift d s p.2)).toNat

theorem node_bound {p : Node} {x y} (hx : encloses p.1 x) (hy : encloses p.2 y)
    (d : ℕ) (s : ℤ) :
    max 0 (max (eval s x) (eval s y)) ≤ unitAt d * value d s p := by
  have h : max (atShift d s p.1) (atShift d s p.2) ≤ (value d s p : ℤ) := by
    unfold value
    omega
  refine max_le (mul_nonneg (unit_pos d).le (Nat.cast_nonneg (value d s p))) (max_le ?_ ?_)
  · exact (shift_bound hx d s).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (le_max_left _ _).trans h) (unit_pos d).le)
  · exact (shift_bound hy d s).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (le_max_right _ _).trans h) (unit_pos d).le)

#print axioms shift_bound
#print axioms node_bound
end Theory05
