import Unified.Theory06.Global

/-! Readers for the whitespace-stripped slices of blocks five and six.
The sign code 2q+1 denotes -q-1, including the case q=0. -/
namespace Unified.Theory06.Raw
open Legacy

def symbol (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n-48)
  else if 65 ≤ n ∧ n ≤ 90 then some (n-55)
  else if 97 ≤ n ∧ n ≤ 122 then some (n-61)
  else none

def digits : List Char → Nat → Nat → Option (List Nat)
  | [], _, m => if m = 1 then some [] else none
  | c::cs, v, m => do
    let k ← symbol c
    if k < 31 then return (v + m*k) :: (← digits cs 0 1)
    else digits cs (v+m*(k-31)) (31*m)

def read (s : String) := digits s.toList 0 1

def unzig (n : Nat) : Int := if n % 2 = 0 then (n/2 : Nat) else -((n/2 : Nat) : Int)-1

def entries : Nat → List Nat → Nat → Option Int
  | 0, [], _ => some 0
  | k+1, i::v::rest, lo => do
    guard (lo ≤ i ∧ i < 19 ∧ 0 < v ∧ v < 2^96)
    let z ← entries k rest (i+1)
    return unzig v * 2^(96*i) + z
  | _, _, _ => none

def sparse (s : String) : Option Nat := do
  let n::xs ← read s | none
  let z ← entries n xs 0
  return (z + (2^95 : Int) * ((2^(96*19)-1)/(2^96-1))).toNat

def weights : Nat → List Nat → Option (Nat × List Nat)
  | 0, xs => some (0,xs)
  | k+1, j::w::xs => do
    guard (j < 1024 ∧ 0 < w ∧ w < 2^46)
    let (z,t) ← weights k xs
    return (j+1024*w+2^56*z,t)
  | _, _ => none

/-- A row consisting of one dual on matrix 0. -/
def one : List Nat → Option ((Nat × Nat) × List Nat)
  | 7::8::0::n::xs => do
    let (z,t) ← weights n xs
    return ((n,z),t)
  | _ => none

def many : Nat → List Nat → Option (List (Nat × Nat))
  | 0, [] => some []
  | 0, _ => none
  | k+1, xs => do
    let (p,t) ← one xs
    return p :: (← many k t)

/-- 19 events: leaf, chord, test, then eight marker/dual pairs. -/
def panel (s : String) : Option (List (Nat × Nat)) := do
  let 19::0::4::6::8::xs ← read s | none
  many 8 xs

def asRay (p : Nat × Nat) : Ray := ⟨1,829,[⟨⟨0,0,1,0,0,0⟩,p.1,p.2⟩]⟩

def baseRow (index code : Nat) : Legacy.Row := ⟨1,index,0,code,0⟩

/-- Only box, index and coefficients are read by the residual checks.
The two unused scale fields carry no claim about interval certificates. -/
def select (x : Nat × String) : Option Legacy.Row := do
  return baseRow x.1 (← sparse x.2)

end Unified.Theory06.Raw
