import Unified.Joint104.ProjectionAt
import Unified.Joint104.ParameterProduct
import Unified.Joint104.PackedBasis

namespace Joint104.Literal.ControlPack
open Fixed Control

def wordAbs (v i : Nat) := (((((v >>> (512*i)) % 2^512 : Nat) : Int)-2^230)).natAbs
theorem wordAbs_eq (v i : Nat) : wordAbs v i = (decode v i).natAbs := by
  rw [wordAbs,decode,Block.digit_shift]

def maxWord (v : Nat) :=
  (List.range 110).foldl (fun a i => max a (wordAbs v i)) 0

def peak (xs : List Nat) := (xs.map maxWord).foldl max 0
def maximum (xs : List (List Nat)) := (xs.map peak).foldl max 0

def cap : Nat := 2^230-1

def localSite (d : Control.Data) (c : Nat) : Site :=
  ⟨((d.weights[c]?).getD []).map I.lo, lower d.h, lower (d.maps[c]?.getD []),cap,cap,cap,cap⟩

def fresh (d : Control.Data) (basis : List Nat) := applyRows basis (lower d.p)

def siteTest (d : Control.Data) (raw : List (List Nat)) (basis : List Nat) (c : Nat) :=
  let w := localSite d c
  w.derivative.length == 9 && w.coefficients.length == 15 &&
    pass w raw (fresh d basis)

def siteWords (d : Control.Data) (raw : List (List Nat)) (basis : List Nat) (c : Nat) :=
  columns (localSite d c) raw (fresh d basis)

/-- The table magnitude is shared across five panels, as are both products
before the site-dependent subtraction. The basis width covers all 55 panels. -/
def projected (d : Control.Data) (raw : List (List Nat)) (c : Nat) :=
  transformed raw (localSite d c).parameter

def projectedCharge (d : Control.Data) (raw : List (List Nat)) :=
  charge 247 ⟨0,maximum raw⟩ (measure d.weights)

def correctionCharge (d : Control.Data) (raw : List (List Nat)) (cs : List Nat) :=
  charge 20 ⟨projectedCharge d raw,maximum (cs.map (projected d raw))⟩ (measure d.h)

def fieldCharge (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (e : Int) (c : Nat) :=
  let mixed := subtract (localSite d c) raw (fresh d basis)
  charge 17 ⟨e,peak mixed⟩ (measure (d.maps[c]?.getD []))

def fieldSize (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (e : Int) (cs : List Nat) : Control.Size :=
  ⟨(cs.map (fieldCharge d raw basis e)).foldl max 0, maximum (cs.map (siteWords d raw basis))⟩

def stacked (d : Control.Data) (raw : List (List Nat)) (basis : List Nat) (count : Nat) :=
  (List.range count).map (siteWords d raw basis)

def converted (d : Control.Data) (raw : List (List Nat)) (basis : List Nat) (count : Nat) :=
  d.param.low.map (collected (stacked d raw basis count))

def parameterCharge (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (whole : Control.Size) (count : Nat) :=
  let cs := List.range count
  let e := charge 20 whole (measure d.p) + correctionCharge d raw cs
  charge count ⟨d.param.e,d.param.ma.toNat⟩ (fieldSize d raw basis e cs)

theorem exactSite {d : Control.Data} {raw basis p c}
    (a : Input p raw) (g : sourceBasis p basis)
    (h : (lower d.p).all (fun w => accepts cap w basis) = true)
    (y : siteTest d raw basis c = true) :
    let s := localSite d c
    (siteWords d raw basis c).length = 15 ∧ Ready (siteWords d raw basis c) ∧
    ∀ i < 5, ∀ j < 22,
      readRow (22*i+j) (siteWords d raw basis c) =
        calculate (fieldRow s p i j (unshifted (p+i) j d.p)) s.coefficients := by
  simp only [siteTest,Bool.and_eq_true,beq_iff_eq] at y
  have b := basisProduct g h
  have q := siteProduct a b.1 y.2
  refine ⟨?_,q.1,?_⟩
  · rw [siteWords,columns,applyRows,List.length_map]
    exact y.1.2
  intro i hi j hj
  rw [← (b.2 i hi j hj).1]
  exact (q.2 i hi j hj).2.2.2.2

#print axioms exactSite
end Joint104.Literal.ControlPack
