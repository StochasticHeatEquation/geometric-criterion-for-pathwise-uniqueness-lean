import Unified.Joint104.Power
import Unified.Joint104.Joint

namespace Joint104.Shift
open Angular Literal Literal.Fixed Literal.Forms Literal.Selection Base Power
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

structure Bound where
  n : Nat
  d : Nat
  e : Nat
  q : Nat
  deriving DecidableEq

def bound (x : Entry) : Bound := ⟨x.out.n,x.out.nd,x.eps,x.ed⟩
def Bound.N (b : Bound) := divInt (point b.n) b.d
def Bound.eps (b : Bound) := divInt (point b.e) b.q

def rat (a q : Int) := divInt (point a) q

/-- An optional square root is required exactly for the exponential branch. -/
def trials (u : Nat) (g : Family) (top : Bound) (r : Option I) : Option (List I) := do
  let lam := rat g.lam g.q
  if g.flag = 1 then
    let d ← r
    guard (Root lam d ∧ 0 < d.lo)
    let t ← exp? (percent 158 - percent 96 / d)
    return [46,65,87,112,149].map fun i => t*percent i
  guard (g.flag = 0 ∧ r = none ∧ 0 < top.N.lo)
  let a := rat g.a g.q
  let b := rat g.b0 g.q
  let cap := Entropy.upper (one-percent 40*lam+percent 64*a+percent 38*b) (beta 25)
  [42,80,125].mapM fun i =>
    power? (Entropy.upper (cap*percent i/top.N) (beta 1)) (one+beta u)

def intercept (j : Nat) (x : Bound) (s : I) : Option I := do
  if j = 0 then return point 0
  let b := beta j
  guard (0 < b.lo ∧ 0 < (one+b).lo ∧ 0 < s.lo)
  let h := one/(one+b)
  let v ← power? (x.N*h/s) (one/b)
  return x.N*(one-h)*v

def tangent (l u : Nat) (x y : Bound) (t : I) : Option (Option (I × I)) := do
  guard (0 < (one+beta u).lo)
  let q := one/(one+beta u)
  let z ← power? t (q-one)
  let k := up (y.N*q*z).hi (2^188)
  let s := if l = 0 ∧ k*x.d < (x.n:Int)*2^36 then x.N else rat k (2^36)
  if s.hi ≤ 0 then return none
  guard (0 < s.lo)
  let a ← intercept l x s
  let b ← intercept u y s
  let c := Entropy.upper a b
  if 10*S < c.lo then return none
  return some (s,c)

def evaluate (l u : Nat) (g : Family) (x y : Bound) (r : Option I) :
    Option (List (I × I)) := do
  guard (l < u ∧ u ≤ 500 ∧ 0 < g.q ∧ 0 < g.lam ∧ 0 < x.d ∧ 0 < y.d ∧
    0 < x.q ∧ 0 < y.q ∧ 0 < x.n ∧ 0 < y.n ∧ x.n ≤ 100*x.d ∧ y.n ≤ 22*y.d)
  let ts ← trials u g y r
  let cs ← ts.mapM (tangent l u x y)
  return cs.filterMap id

def column (g : Family) (x y : Bound) (p : I × I) (j : Nat) : I :=
  let lam := rat g.lam g.q
  match j with
  | 0 => one - Entropy.upper x.eps y.eps - p.2
  | 1 => -p.1
  | 3 => -lam
  | 4 => -(lam*(one-rat g.b g.q))
  | 9 => rat g.a g.q
  | 11 => rat g.b0 g.q
  | 12 => -(p.1*rat g.w g.q)
  | _ => point 0

abbrev Key := Nat × Nat × Nat
structure Trial where
  key : Key
  root : Option I
  kept : List (I × I)

def code (k : Key) := (k.1*501+k.2.1)*1024+k.2.2

inductive Tree where
  | page (xs : List Trial)
  | fork (n : Nat) (left right : Tree)

def find (k : Key) : Tree → Option Trial
  | .page xs => xs.find? fun t => t.key == k
  | .fork n a b => if code k < n then find k a else find k b

def Good (p : Trial → Prop) : Tree → Prop
  | .page xs => ∀ t ∈ xs, p t
  | .fork _ a b => Good p a ∧ Good p b

theorem locate {p tree} (h : Good p tree) {k t} (e : find k tree = some t) :
    t.key = k ∧ p t := by
  induction tree with
  | page xs =>
    rw [find] at e
    have key := List.find?_some e
    exact ⟨eq_of_beq key, h t (List.mem_of_find?_eq_some e)⟩
  | fork n a b iha ihb =>
    rw [find] at e
    split at e
    · exact iha h.1 e
    · exact ihb h.2 e

end Joint104.Shift
