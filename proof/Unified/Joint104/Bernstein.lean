import Unified.Joint104.Orders
import Unified.Joint104.Requests

namespace Joint104.Bernstein
open Literal Literal.Local
abbrev Poly := List Int

/-- Original units are 2^(-38). Clear denominators for the two degree
increments and for one division by v. Each division is checked for exactness. -/
def factor : Nat := 18*19*232792560
def unit : Nat := 2^38*factor
def exactDiv (x : Int) (d : Nat) : Option Int :=
  if 0 < d ∧ x % d = 0 then some (x/d) else none

def get (p : Poly) (i : Nat) : Int := p[i]?.getD 0

/-- Degree n-1 to degree n, using the two adjacent Bernstein coefficients. -/
def elevate (p : Poly) : Option Poly :=
  let n := p.length
  (List.range (n+1)).mapM fun i =>
    exactDiv ((n-i : Nat)*get p i + i*get p (i-1)) n

/-- For degree n-1 the coefficient of Bᵢⁿ in v(1-v)b' - 6vb is
i ((n-i)(bᵢ-bᵢ₋₁)-6 bᵢ₋₁) / n. -/
def D (p : Poly) : Option Poly :=
  let n := p.length
  (List.range (n+1)).mapM fun i =>
    exactDiv (i*((n-i : Nat)*(get p i-get p (i-1))-6*get p (i-1))) n

/-- (1-v)Bᵢⁿ/v = (n-i+1) Bᵢ₋₁ⁿ/i. No division at zero. -/
def jump (p : Poly) : Option Poly := do
  guard (p.head? = some 0)
  let n := p.length-1
  let q ← (List.range n).mapM fun i => exactDiv ((n-i : Nat)*get p (i+1)) (i+1)
  return q ++ [0]

def degree19 (p : Poly) : Option Poly := do
  match p.length with
  | 18 => elevate (← elevate p)
  | 19 => elevate p
  | 20 => return p
  | _ => none

def polys (w : List Int) : Option (List Poly) := do
  guard (w.length = 90)
  let read := fun i => ((w.drop (18*i)).take 18).map (fun (x : Int) => x*factor)
  let s := read 0
  let b := read 1
  let f := read 2
  let j := read 3
  let p := read 4
  guard (j.head? = some 0)
  let ds ← D s
  let dj ← D j
  let dp ← D p
  let a := [s,b,f,j,p,ds,← D f,dj,dp]
  let da ← a.mapM D
  let js ← [ds,← D ds,← D b,j,dj,← D dj,dp,← D dp].mapM jump
  (a ++ da ++ js).mapM degree19

def peak (ps : List Poly) : Nat :=
  ps.foldl (fun m p => p.foldl (fun n x => max n x.natAbs) m) unit

structure Row where
  id : Nat
  x : Nat
  y : Nat
  lo : Nat
  hi : Nat
  weights : List Int

def Good (r : Row) (a : Input) (b : Box) :=
  r.id = a.id ∧ r.x = a.x ∧ r.y = a.y ∧ r.lo = a.lo ∧ r.hi = a.hi ∧
  Angular.edges[r.id]? = some (some (r.lo,r.hi)) ∧ valid a b ∧
  r.weights.length = 90 ∧ r.weights[54]? = some 0 ∧
  ∃ ps, polys r.weights = some ps ∧ ps.length = 26 ∧
    (∀ p ∈ ps, p.length = 20) ∧ peak ps*a.q = unit*a.m

def test (r : Row) (a : Input) (b : Box) :=
  decide (r.id = a.id ∧ r.x = a.x ∧ r.y = a.y ∧ r.lo = a.lo ∧ r.hi = a.hi ∧
    Angular.edges[r.id]? = some (some (r.lo,r.hi)) ∧ valid a b ∧
    r.weights.length = 90 ∧ r.weights[54]? = some 0) &&
    match polys r.weights with
    | none => false
    | some ps => decide (ps.length = 26 ∧ (∀ p ∈ ps, p.length = 20) ∧ peak ps*a.q = unit*a.m)

theorem accepted {r a b} (h : test r a b = true) : Good r a b := by
  cases e : polys r.weights with
  | none => simp [test,e] at h
  | some ps =>
    simp only [test,e,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉⟩,v⟩ := h
    exact ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,ps,e,v⟩

end Joint104.Bernstein
