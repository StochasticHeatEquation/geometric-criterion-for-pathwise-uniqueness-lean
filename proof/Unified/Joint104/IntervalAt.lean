import Unified.Joint104.OrderedInterval
import Unified.Joint104.Throughout

namespace Joint104.Dual
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

/-- All points, including irrational points, in any linearly ordered ring.
Use homogeneous endpoint tests so no division operation is required. -/
def OverInterval (m : Band) (h : Nat → Int) : Prop :=
  ∀ (R : Type) [Ring R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R],
    ∀ x : R, (m.a : R) ≤ x * (m.b : R) → (m.d ≠ 0 → x * (m.d : R) ≤ (m.c : R)) →
      (intercept h : R) + (slope h : R) * x ≤ 0

theorem overInterval {m : Band} {i h} (v : m.Valid)
    (test : Literal.Affine (bandInterval i m) h) : OverInterval m h := by
  intro R ring le lt lawful linear ordered x left right
  obtain ⟨_,_,_,lo,hi⟩ := test
  change intercept h*m.b + slope h*m.a ≤ 0 at lo
  change if m.d = 0 then slope h ≤ 0 else intercept h*m.d + slope h*m.c ≤ 0 at hi
  apply onOrderedInterval (A := m.a) (B := m.b) (C := m.c) (D := m.d)
    (Int.natCast_pos.mpr v.1.1) (Int.natCast_nonneg _) lo _ x
  · simpa only [Ring.intCast_natCast] using left
  · intro h
    have hd : m.d ≠ 0 := fun hz => h (by rw [hz,Int.natCast_zero])
    simpa only [Ring.intCast_natCast] using right hd
  · simpa only [Int.natCast_eq_zero] using hi

#print axioms overInterval
end Joint104.Dual
