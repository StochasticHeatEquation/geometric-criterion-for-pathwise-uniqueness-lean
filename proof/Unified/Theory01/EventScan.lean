import Unified.Theory01.Global

namespace Theory01.Usage
open Framing

/-- Lossless storage of the unmodified sequence of unpacked naturals.
Each limb is a whole word, including counts, tags and multipliers. -/
def limbs : Nat → Nat → List Nat → List Nat
  | 0, _, tail => tail
  | n+1, z, tail => z % 281474976710656 :: limbs n (z / 281474976710656) tail

/-- Counts of extra rows, checked against the 67 interval records separately. -/
def extra (m : Nat) : Nat :=
  if m = 0 then 0 else if m = 2 ∨ m = 26 ∨ m = 55 then 6 else 13

abbrev Pair := Nat × Nat

structure Action where
  tag : Nat
  arg : Nat
  pairs : List Pair

abbrev PanelData := List Action

structure Data where
  box : Nat
  base : Nat
  panels : List PanelData

def readPairs : Nat → List Nat → Option (List Pair × List Nat)
  | 0, xs => some ([],xs)
  | n+1, j::w::xs => do
    let (ps,ys) ← readPairs n xs
    return ((j,w)::ps,ys)
  | _, _ => none

def readAction : List Nat → Option (Action × List Nat)
  | 1::a::xs => if a = 1 ∨ a = 2 then some (⟨1,a,[]⟩,xs) else none
  | 6::n::xs => some (⟨6,n,[]⟩,xs)
  | 8::m::n::xs => do
    let (ps,ys) ← readPairs n xs
    return (⟨8,m,ps⟩,ys)
  | t::xs => if t = 0 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 7 then
      some (⟨t,0,[]⟩,xs) else none
  | [] => none

def many {α : Type} (next : List Nat → Option (α × List Nat)) :
    Nat → List Nat → Option (List α × List Nat)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (a,ys) ← next xs
    let (as',zs) ← many next n ys
    return (a::as',zs)

def readPanel : List Nat → Option (PanelData × List Nat)
  | n::xs => many readAction n xs
  | [] => none

def readBox : List Nat → Option (Data × List Nat)
  | b::l::xs => do
    let (ps,ys) ← many readPanel 56 xs
    return (⟨b,l,ps⟩,ys)
  | _ => none

def legal (l : Nat) (a : Action) : Bool :=
  if a.tag == 8 then
    a.arg < 67 && a.pairs.all (fun p => 0 < p.2 && p.1 < l + extra a.arg)
  else a.pairs.isEmpty

def valid (d : Data) := d.panels.all (fun es => es.all (legal d.base))

def bits {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x ||| bits f xs

def entry (l : Nat) (p : Pair) := if p.1 < l ∧ 0 < p.2 then 2^p.1 else 0
def usedBits (d : Data) :=
  bits (fun es => bits (fun a : Action => bits (entry d.base) a.pairs) es) d.panels
def keyBits (b : Nat) := bits (fun k : Pair => if k.1 = b then 2^k.2 else 0) keys

/-- Both checks are independent. The left hand side only reads Block 6.
The right hand side is computed from the full Block 4 key projection. -/
def inspect (xs : List Nat) : Option (Nat × Nat × Nat) := do
  let (d,[]) ← readBox xs | none
  if valid d then return (d.box,d.base,usedBits d) else none

def Checked (xs : List Nat) (b l : Nat) :=
  inspect xs = some (b,l,keyBits b)

end Theory01.Usage
