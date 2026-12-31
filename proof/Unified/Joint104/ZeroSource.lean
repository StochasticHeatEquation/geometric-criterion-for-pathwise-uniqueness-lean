import Unified.Joint104.FieldMatrix

namespace Joint104.Control
open Literal Literal.Fixed Literal.Upstream
open Bernstein (Poly get)

def fields (ps : List Poly) := ps.take 9 ++ ps.drop 18
def coefficientGrid (ps : List Poly) :=
  (fields ps).map fun p => p.map fun x => divInt (point x) Bernstein.unit

def fieldRadius (a : List Int) (e : Int) (cols : List (List I)) : Int :=
  let m := a.foldl (fun z x => max z x.natAbs) 0
  let n := Cardinal.magnitude cols
  let f := Cardinal.width cols
  1 + up (17*(e*n+f*m+e*f)) S

def cutRow (a : List Int) (e : Int) (cols : List (List I)) :=
  (cols.map (fun col => Cut.dot a (col.map I.lo) / S),fieldRadius a e cols)

/-- Column order of the output transposes the list of local (x,β) pairs. -/
def direct (d : Cut.Data) : Cardinal.Operand := ⟨d.b,d.f,d.mb⟩
def compact (d : Transform.Input) : Cardinal.Operand :=
  ⟨(List.range 15).map (fun j => d.v.map (fun z => (Block.digit z j : Int)-2^230)),d.f,d.mb⟩

def initial (r : Bernstein.Row) (a : Local.Input) (xs ys : List I) :
    Option Cardinal.Operand := do
  guard (Upstream.boxDomain a)
  let ps ← Bernstein.polys r.weights
  let p := coefficientGrid ps
  guard (p.length = 17)
  let c := p.map fun col => (Cardinal.atI col 0).lo
  let mats := boxMatrices a xs ys
  guard (mats.all Prod.fst = true)
  let es := mats.map fun m => cutRow c (Cardinal.width p) m.2
  let out := (List.range 15).map fun j => es.map fun row => (row.1[j]?).getD 0
  let width := (es.map Prod.snd).foldl max 0
  let mag := out.foldl (fun m row => row.foldl (fun n x => max n x.natAbs) m) 0
  return ⟨out,width,mag⟩

def Origin (r : Bernstein.Row) (a : Local.Input) (b : Box) (op : Cardinal.Operand) :=
  initial r a (Cardinal.nodes b.nx) (Cardinal.nodes b.nb) = some op

theorem originOf {r a} {b : Box} {op xs ys}
    (x : Cardinal.Grid xs b.nx) (y : Cardinal.Grid ys b.nb)
    (h : initial r a xs ys = some op) : Origin r a b op := by
  unfold Origin
  rw [← x.1,← y.1]
  exact h
end Joint104.Control
