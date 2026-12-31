import Unified.Joint104.ShiftTerms
import Unified.Joint104.ZeroSource
import Unified.Joint104.ControlRows

namespace Joint104.Control
open Literal Literal.Fixed Literal.Upstream

/-- Lower endpoints are the centers. The scalar radius is shared by the whole matrix. -/
structure Size where
  e : Int
  m : Nat
  deriving DecidableEq

def measure (xs : List (List I)) : Size := ⟨Cardinal.width xs,Cardinal.magnitude xs⟩

def charge (k : Nat) (a b : Size) : Int :=
  1 + up (k*(a.e*b.m+a.m*b.e+a.e*b.e)) S

def lower (xs : List (List I)) := xs.map (fun row => row.map I.lo)

def cardinalAt (xs : List I) (z : I) :=
  (List.range xs.length).map fun i =>
    let x := Cardinal.atI xs i
    let ys := Cardinal.other xs i
    let a := ys.foldl (fun u y => mul u (Width.delta z y)) one
    let b := ys.foldl (fun u y => mul u (Width.delta x y)) one
    (decide (b.hi < 0 ∨ 0 < b.lo),mul a (Cardinal.reciprocal b))

def interpolation (r : Local.Input) (xs ys gx gy : List I) :=
  let a := xs.map fun x =>
    cardinalAt gx (divide (Width.delta (clippedX r x) (Width.ratio 1 3)) (Width.ratio 899 12000))
  let b := ys.map fun y =>
    cardinalAt gy (mul (point 2) (Width.atNode r.lo r.hi 1000 y))
  let w := a.flatMap fun s => b.map fun t => s.flatMap fun x => t.map fun y => mul x.2 y.2
  (a.all (fun row => row.all Prod.fst) && b.all (fun row => row.all Prod.fst), w)

def derivativeGrid (ps : List Bernstein.Poly) :=
  ((ps.drop 9).take 9).map fun col => col.map fun x => divInt (point x) Bernstein.unit

def basisPanel (p : Nat) (xs : List I) :=
  xs.map fun x => Width.basis (amplitudeNode p x)

def basisGrid (xs : List I) := (List.range 55).flatMap fun i => basisPanel i xs

structure Data where
  weights : List (List I)
  p : List (List I)
  h : List (List I)
  maps : List (List (List I))
  param : Cardinal.Operand
  deriving DecidableEq

def operands (r : Local.Input) (row : Bernstein.Row) (xs ys gx gy : List I) :
    Option (List (List I) × List (List I) × List (List I) × List (List (List I))) := do
  guard (boxDomain r)
  let ps ← Bernstein.polys row.weights
  let p := coefficientGrid ps
  let h := derivativeGrid ps
  guard (p.length = 17 ∧ h.length = 9)
  guard (p.all (fun v => v.length == 20) && h.all (fun v => v.length == 20))
  let matrices := boxMatrices r xs ys
  guard (matrices.all Prod.fst)
  let ws := interpolation r xs ys gx gy
  guard ws.1
  return (ws.2,p,h,matrices.map Prod.snd)

def derive (r : Local.Input) (row : Bernstein.Row) (xs ys gx gy : List I) : Option Data :=
  (operands r row xs ys gx gy).map fun (ws,p,h,mats) =>
    ⟨ws,p,h,mats,Cardinal.reference (Cardinal.computed xs) (Cardinal.computed ys)⟩

def Source (r : Local.Input) (row : Bernstein.Row) (b : Box) (d : Data) :=
  derive r row (Cardinal.nodes b.nx) (Cardinal.nodes b.nb)
    (Cardinal.nodes 13) (Cardinal.nodes 19) = some d

theorem sourceOf {r row} {b : Box} {d xs ys gx gy}
    (x : Cardinal.Grid xs b.nx) (y : Cardinal.Grid ys b.nb)
    (a : Cardinal.Grid gx 13) (c : Cardinal.Grid gy 19)
    (h : derive r row xs ys gx gy = some d) : Source r row b d := by
  rw [x.1,y.1,a.1,c.1] at h
  exact h

theorem parameterComputed {r row b d} (a : Source r row b d) :
    d.param = Cardinal.expected b := by
  unfold Source derive at a
  obtain ⟨⟨ws,p,h,mats⟩,_,rfl⟩ := Option.map_eq_some_iff.mp a
  rfl

#print axioms sourceOf
#print axioms parameterComputed
end Joint104.Control
