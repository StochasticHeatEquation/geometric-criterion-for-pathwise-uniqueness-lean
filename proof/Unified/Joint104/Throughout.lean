import Unified.Joint104.Residual

namespace Joint104.Dual
open Theory01.Usage

def intercept (h : Nat → Int) :=
  h 0 + ([6,9,11,14,16,17,18].map fun i => max (h i) 0).sum

def slope (h : Nat → Int) :=
  h 1 + (max (h 2) 0 + max (h 13) 0 + max (h 15) 0) +
    ([7,8,10,12].map fun i => max (h i) 0).sum

/-- Homogeneous coordinates for every rational point of the interval. -/
def Inside (m : Band) (p q : Int) :=
  0 < q ∧ m.a*q ≤ p*m.b ∧ (m.d ≠ 0 → p*m.d ≤ m.c*q)

def Throughout (m : Band) (h : Nat → Int) :=
  ∀ p q : Int, Inside m p q → intercept h*q + slope h*p ≤ 0

theorem extendFrom {a d A B p q : Int} (pos : 0 < B) (hq : 0 < q)
    (edge : a*B+d*A ≤ 0) (mono : d*(p*B) ≤ d*(A*q)) :
    a*q+d*p ≤ 0 := by
  have h := Int.mul_nonpos_of_nonpos_of_nonneg edge (Int.le_of_lt hq)
  apply Int.le_of_mul_le_mul_left _ pos
  rw [Int.mul_zero,Int.mul_comm B,Int.add_mul,Int.mul_right_comm a q,Int.mul_assoc d]
  rw [Int.add_mul,Int.mul_assoc d] at h
  exact Int.le_trans (Int.add_le_add_left mono _) h

theorem throughout {m : Band} {i h} (v : m.Valid)
    (test : Literal.Affine (bandInterval i m) h) : Throughout m h := by
  intro p q inside
  obtain ⟨hq,left,right⟩ := inside
  obtain ⟨_,_,_,lo,hi⟩ := test
  change intercept h*m.b + slope h*m.a ≤ 0 at lo
  change if m.d = 0 then slope h ≤ 0 else intercept h*m.d + slope h*m.c ≤ 0 at hi
  by_cases d : slope h ≤ 0
  · exact extendFrom (Int.natCast_pos.mpr v.1.1) hq lo
      (Int.mul_le_mul_of_nonpos_left d left)
  · have hd : m.d ≠ 0 := by
      intro e
      rw [ite_eq_left e] at hi
      exact d hi
    rw [ite_eq_right hd] at hi
    exact extendFrom (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hd)) hq hi
      (Int.mul_le_mul_of_nonneg_left (right hd) (by omega))

theorem dualInterval {d v code active rest next} (ob : Obligation d v code active rest next)
    (tag : v.event.tag = 8) :
    ∃ drop r m, active = some (drop,r) ∧ payload.bands[v.event.arg]? = some m ∧
      m.Valid ∧ Literal.Affine (bandInterval v.event.arg m) (Difference d m drop r v.event.pairs) ∧
      Throughout m (Difference d m drop r v.event.pairs) := by
  obtain ⟨drop,r,m,e,_,_,loc,mv,ok⟩ := ob.2 tag
  exact ⟨drop,r,m,e,loc,mv,ok,throughout mv ok⟩

#print axioms dualInterval
end Joint104.Dual
