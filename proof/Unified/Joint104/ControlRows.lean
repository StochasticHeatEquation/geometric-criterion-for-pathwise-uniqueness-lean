import Lean
import Unified.Joint104.PositiveProgram
import Unified.Joint104.Conversions

namespace Joint104.Literal.Nonzero
open Lean Elab Term

/-- The compact source contains 15 lanes of 231 bits, in coordinate order.
The kernel checks the resulting integers in the local product term. -/
elab "fieldRows%" xs:num+ : term => do
  let mut result := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)
  for x in xs.reverse do
    let mut bits := x.getNat
    let mut word := 0
    for i in [0:15] do
      word := word + ((bits % 2^231) <<< (512*i))
      bits := bits >>> 231
    unless bits == 0 do throwError "field row overflow"
    result := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit word) result
  return result

def Converts (c : Config) :=
  let ys := Cardinal.computed (Cardinal.nodes 22)
  c.weights = Cardinal.encoded ys ∧ c.e = Cardinal.width ys ∧ c.ma = Cardinal.magnitude ys

theorem converts {c : Config} (a : c.weights = Cardinal.encoded Cardinal.ys22 ∧
    c.e = Cardinal.width Cardinal.ys22 ∧ c.ma = Cardinal.magnitude Cardinal.ys22) :
    Converts c := by
  unfold Converts
  rw [Cardinal.exact22]
  exact a

def Dominates (b : Box) (r : Local.Input) (l : Lanes.Leaf)
    (d : Config) (vs : List (List Nat)) :=
  Converts d ∧ header d r b l = true ∧ BlockOK d r b l 0 vs (b.nx*b.nb)

theorem dominates {b r l d vs} (h : Dominates b r l d vs) {u : Nat}
    (hu : u < b.nx*b.nb) {k : Nat} (hk : k < 22) {j : Nat} (hj : j < 15) :
    ∃ v w, vs[u]? = some v ∧ (Cardinal.encoded (Cardinal.computed (Cardinal.nodes 22)))[k]? = some w ∧
      Cut.dominates (Lanes.atLayer l.layers k) b u j (finish d r j (total j v w)) := by
  obtain ⟨hconv,hh,hv,each⟩ := h
  have hw : k < d.weights.length := by
    simp only [header,Bool.and_eq_true,beq_iff_eq] at hh
    rw [hh.1.2]; exact hk
  rw [← hv] at hu
  refine ⟨vs[u],d.weights[k],List.getElem?_eq_getElem hu,?_,?_⟩
  · rw [← hconv.1,List.getElem?_eq_getElem hw]
  · simpa only [Nat.zero_add] using (each u hu).2 k hw j hj

#print axioms dominates
end Joint104.Literal.Nonzero
