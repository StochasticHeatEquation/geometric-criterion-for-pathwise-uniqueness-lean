import Init.Grind.Ordered.Ring

namespace Joint104.Dual
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type u} [Ring R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem fromEdge {a d A B : Int} {x : R} (pos : 0 < B)
    (edge : a * B + d * A ≤ 0) (mono : (d : R) * (x * (B : R)) ≤ (d : R) * (A : R)) :
    (a : R) + (d : R) * x ≤ 0 := by
  have e := OrderedRing.nonpos_intCast_of_nonpos (R := R) _ edge
  rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul] at e
  apply LinearOrder.le_of_not_lt
  intro h
  have step := OrderedRing.mul_pos h (OrderedRing.pos_intCast_of_pos B pos)
  rw [Semiring.right_distrib, Semiring.mul_assoc] at step
  exact Preorder.lt_irrefl (0 : R) (Preorder.lt_of_lt_of_le
    (Preorder.lt_of_lt_of_le step (OrderedAdd.add_le_right _ mono)) e)

/-- The interval point need not have a rational representation. The zero
denominator on the right denotes a half-line. -/
theorem onOrderedInterval {a d A B C D : Int} (pos : 0 < B) (nonneg : 0 ≤ D)
    (lo : a * B + d * A ≤ 0)
    (hi : if D = 0 then d ≤ 0 else a * D + d * C ≤ 0)
    (x : R) (left : (A : R) ≤ x * (B : R))
    (right : D ≠ 0 → x * (D : R) ≤ (C : R)) :
    (a : R) + (d : R) * x ≤ 0 := by
  by_cases sign : d ≤ 0
  · exact fromEdge pos lo (OrderedRing.mul_le_mul_of_nonpos_left left
      (OrderedRing.nonpos_intCast_of_nonpos d sign))
  · have finite : D ≠ 0 := by
      intro zero
      rw [if_pos zero] at hi
      exact sign hi
    rw [if_neg finite] at hi
    exact fromEdge (show 0 < D by omega) hi (OrderedRing.mul_le_mul_of_nonneg_left
      (right finite) (OrderedRing.nonneg_intCast_of_nonneg d (by omega)))

#print axioms onOrderedInterval
end Joint104.Dual
