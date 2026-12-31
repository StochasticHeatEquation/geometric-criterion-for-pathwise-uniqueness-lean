import Unified.Joint104.Derive

namespace Joint104.Power
open Literal Literal.Fixed Literal.Forms Literal.Catalogue Literal.Selection Base
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def beta (j : Nat) := divInt (point j) 1000

def exp? (x : I) : Option I :=
  if Trans.halvings (Int.ofNat x.lo.natAbs) ≤ 20 ∧
     Trans.halvings (Int.ofNat x.hi.natAbs) ≤ 20 then some (Trans.expGrid x)
  else none

def power? (x y : I) : Option I :=
  if Trans.legal x.lo ∧ Trans.legal x.hi then exp? (Trans.logGrid x * y)
  else none

/-- The outer option tracks arithmetic errors. The inner option encodes
the exceptional infinite value at h = 1 or a failed cut. -/
abbrev Cut := Option (Option I)

def young (i j : Nat) (t : I) : Cut := do
  guard (0 < t.lo)
  if j = 0 then return some t
  if j*(1+i) = 1000 then
    return if t.hi ≤ S then some (point 0) else none
  guard (j*(1+i) < 1000 ∧ 0 < (beta j).lo)
  let h := one / beta j - point i
  guard (0 < (h-one).lo ∧ 0 < h.lo)
  let v ← power? (t/h) (h/(h-one))
  return some ((h-one)*v)

def loss (i l u : Nat) (t : I) : Cut := do
  let a ← young i l t
  let b ← young i u t
  match a,b with
  | some x, some y =>
    let z := Entropy.upper x y
    return if z.hi < 100000*S then some z else none
  | _,_ => return none

def grid (idx : Nat) :=
  ((auxiliary[idx]?.getD []).map fun p => divInt (point p.1) p.2) ++ [one]

abbrev Kept := List (I × I)
abbrev Window := Kept × Kept × Kept

def retain (l u idx : Nat) : Option Kept := do
  let values ← (grid idx).mapM fun t => do
    let z ← loss 1 l u t
    return z.map (fun w => (t,w))
  return values.filterMap id

def compute (l u : Nat) : Option Window := do
  guard (l < u ∧ u ≤ 500)
  return (← retain l u 3, ← retain l u 4, ← retain l u 7)

def size (w : Window) := w.1.length + w.2.1.length * w.2.2.length

def single (p : I × I) (j : Nat) : I :=
  if j = 5 then -one else normal *
    (if j = 15 then p.1 else if j = 1 then -p.2 else point 0)

def mixed (x y : I × I) (j : Nat) : I :=
  if j = 5 then -one else normal *
    (if j = 13 then x.1-y.1 else if j = 12 then y.2-x.2
     else if j = 15 then y.1 else if j = 1 then -y.2 else point 0)

def column (w : Window) (k : Nat) : Option (Nat → I) := do
  if k < w.1.length then return single (← w.1[k]?)
  let n := k-w.1.length
  let d := w.2.2.length
  guard (0 < d)
  return mixed (← w.2.1[n/d]?) (← w.2.2[n%d]?)

def same (z : Line) (f : Nat → I) :=
  (List.finRange 19).all fun i => z.lower i == (f i.val).lo

theorem same_iff {z f} : same z f = true ↔ ∀ i : Fin 19, z.lower i = (f i.val).lo := by
  simp only [same,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

end Joint104.Power
