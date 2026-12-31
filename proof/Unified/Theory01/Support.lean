import Unified.Theory01.Requests

namespace Theory01

/-- Decode one complete Block 5 row. Only symbols from the prescribed
alphabet are allowed. An unterminated final digit string is an error. -/
def symbol (n : Nat) : Option Nat :=
  if 48 ≤ n ∧ n ≤ 57 then some (n-48)
  else if 65 ≤ n ∧ n ≤ 90 then some (n-65+10)
  else if 97 ≤ n ∧ n ≤ 122 then some (n-97+36)
  else none

def unpack : List Char → Nat → Nat → Option (List Nat)
  | [], _, m => if m = 1 then some [] else none
  | c::cs, v, m => do
    let i ← symbol c.toNat
    let w := v + (i%31)*m
    if i < 31 then return w :: (← unpack cs 0 1)
    else unpack cs w (m*31)

def sparse : List Nat → List Nat → Row → Option Row
  | [], _, v => some v
  | j::z::zs, seen, v =>
    if h : j < 19 then
      if j ∈ seen then none
      else
        let t := Int.ofNat (z/2)
        sparse zs (j::seen) (v.set j (if z%2 = 0 then t else -t-1) h)
    else none
  | [_], _, _ => none

def decodeRow (s : String) : Option Row := do
  let n :: zs ← unpack s.toList 0 1 | none
  if zs.length = 2*n then sparse zs [] (Vector.replicate 19 0)
  else none

/-- A shifted base specification, with the two vertical endpoints of its box.
The ordinal is family-local, while the row index is box-local. -/
structure Shifted where
  source : Fin 12548
  box : Box
  index : Nat
  family : Nat
  ordinal : Nat
  shift : Int
  lower : Fin 501
  upper : Fin 501
  row : Row

def Shifted.base (r : Shifted) : Base :=
  ⟨some ⟨some r.family,r.ordinal,r.shift⟩,r.row⟩

def Shifted.reads (r : Shifted) (lo hi : Entry) : List Read :=
  [.basePos r.source (r.box,r.index), .base (r.box,r.index) r.base,
   .fam r.family lo.shared, .fam r.family hi.shared,
   .point (r.lower,r.family) lo.data, .point (r.upper,r.family) hi.data]

/-- Projection of one positive multiplier from a dual event. No assertion
about the remaining events is made here. -/
structure Use where
  box : Box
  panel : Panel
  event : Nat
  interval : Fin 67
  pairIndex : Nat
  index : Nat
  weight : Nat
  length : Nat

def pairs : List Nat → Option (List (Nat × Nat))
  | [] => some []
  | j::w::rest => do
    if w = 0 then none else return (j,w) :: (← pairs rest)
  | [_] => none

def pairAt (s : String) (n : Nat) : Option (Nat × Nat × Nat) := do
  let 8 :: m :: count :: rest ← unpack s.toList 0 1 | none
  let items ← pairs rest
  if items.length = count ∧ m < 67 then
    let item ← items[n]?
    return (m,item)
  else none

/-- This checks the complete packed dual event's arity and positivity, and
the precise zero-based address of the cited pair inside that event. -/
def ReadsPair (s : String) (d : Use) : Prop :=
  pairAt s d.pairIndex = some (d.interval.val,d.index,d.weight)

def Use.reads (d : Use) (v : Base) : List Read :=
  [.size d.box d.length, .base (d.box,d.index) v]

def Aligned (r : Shifted) (lo hi : Entry) (d : Use) : Prop :=
  lo.key = (r.lower,r.family) ∧ hi.key = (r.upper,r.family) ∧
  r.lower < r.upper ∧ d.box = r.box ∧ d.index = r.index ∧
  d.index < d.length ∧ 0 < d.weight

/-- The same two endpoint values, *one* family specification, one ordered
Block 4 address and *one* Block 5 row are recovered at the two lookup sites. -/
def SharedUse {jobs} (g : Archive jobs) (r : Shifted) (lo hi : Entry) (d : Use) :=
  Linked g lo ∧ Linked g hi ∧ Aligned r lo hi d ∧
  (∃ h, g (.family r.family) h = lo.shared ∧ lo.shared = hi.shared) ∧
  (∃ h, g (.choiceAt r.source) h = (r.box,r.index)) ∧
  (∃ h, g (.baseLength d.box) h = d.length) ∧
  (∃ h, g (.row (d.box,d.index)) h = r.base)

theorem share {jobs} {g : Archive jobs} (h : Honors g)
    {r : Shifted} {lo hi : Entry} {d : Use} {v : Base}
    (l : lo.reads ∈ jobs) (u : hi.reads ∈ jobs)
    (s : r.reads lo hi ∈ jobs) (t : d.reads v ∈ jobs)
    (a : Aligned r lo hi d) : SharedUse g r lo hi d ∧ v = r.base := by
  have L : ∃ p, g (.family r.family) p = lo.shared :=
    h.get s (r := .fam r.family lo.shared) (by simp [Shifted.reads])
  have H : ∃ p, g (.family r.family) p = hi.shared :=
    h.get s (r := .fam r.family hi.shared) (by simp [Shifted.reads])
  obtain ⟨p,hp⟩ := L
  obtain ⟨q,hq⟩ := H
  have B : ∃ z, g (.row (r.box,r.index)) z = r.base :=
    h.get s (r := .base (r.box,r.index) r.base) (by simp [Shifted.reads])
  have D : ∃ z, g (.row (d.box,d.index)) z = v :=
    h.get t (r := .base (d.box,d.index) v) (by simp [Use.reads])
  have loc : (d.box,d.index) = (r.box,r.index) :=
    Prod.ext a.2.2.2.1 a.2.2.2.2.1
  rw [loc] at D
  obtain ⟨z,hz⟩ := B
  obtain ⟨w,hw⟩ := D
  refine ⟨⟨h.link l,h.link u,a,⟨p,hp,hp.symm.trans hq⟩,?_,?_,?_⟩,hw.symm.trans hz⟩
  · exact h.get s (r := .basePos r.source (r.box,r.index)) (by simp [Shifted.reads])
  · exact h.get t (r := .size d.box d.length) (by simp [Use.reads])
  · rw [loc]
    exact ⟨z,hz⟩

#print axioms share
end Theory01
