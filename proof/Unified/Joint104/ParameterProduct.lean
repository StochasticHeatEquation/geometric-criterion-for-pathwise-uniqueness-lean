import Unified.Joint104.ControlStack
import Unified.Joint104.ControlRows

namespace Joint104.Literal.ControlPack
open Width

/-- At one output coordinate, all local grid values are packed in the same
five-panel order. The input to the parameter product is the column at j. -/
def select (j : Nat) (ys : List (List Nat)) :=
  ys.map fun row => (row[j]?).getD 0

def collected (ys : List (List Nat)) (w : List Int) :=
  (List.range 15).map fun j => value w (select j ys)

def checked (m : Nat) (ys : List (List Nat)) (w : List Int) :=
  (List.range 15).all fun j => accepts m w (select j ys)

def FieldWords (ys : List (List Nat)) :=
  ∀ y ∈ ys, y.length = 15 ∧ Ready y

theorem columnReady {ys j} (a : FieldWords ys) (hj : j < 15) : Ready (select j ys) := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  have g := a v hv
  have h : j < v.length := by rw [g.1]; exact hj
  rw [List.getElem?_eq_getElem h]
  exact g.2 _ (List.getElem_mem h)

theorem readColumn {ys j} (a : FieldWords ys) (hj : j < 15) (n : Nat) :
    readRow n (select j ys) = (ys.map fun y => ((readRow n y)[j]?).getD 0) := by
  rw [readRow,select,List.map_map]
  apply List.map_congr_left
  intro v hv
  have h : j < v.length := by rw [(a v hv).1]; exact hj
  simp only [Function.comp_apply,readRow,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.getD_some]

theorem columnAt {ys w m j} (a : FieldWords ys) (hk : checked m ys w = true)
    (hj : j < 15) (n : Nat) (hn : n < 110) :
    ∃ z, (collected ys w)[j]? = some z ∧ Block.Bound 231 z ∧
      decode z n = quantized (ys.map fun y => ((readRow n y)[j]?).getD 0) w ∧
      (decode z n).natAbs ≤ m := by
  have t := List.all_eq_true.mp (show (List.range 15).all
    (fun j => accepts m w (select j ys)) = true from hk) _ (List.mem_range.mpr hj)
  obtain ⟨_,bound,ok⟩ := accepted (columnReady a hj) t
  have q := ok n hn
  rw [readColumn a hj] at q
  refine ⟨_,?_,bound,q⟩
  rw [collected,List.getElem?_map,List.getElem?_eq_getElem (by simpa using hj),List.getElem_range]
  rfl

def crossed (i : Nat) (out v : List Nat) :=
  v.length == 22 && out.length == 15 &&
  (List.range 22).all fun h => (List.range 15).all fun j =>
    Block.digit (v[h]?.getD 0) j == Block.digit (out[j]?.getD 0) (22*i+h)

theorem crossedAt {i ys w m v} (a : FieldWords ys) (hk : checked m ys w = true)
    (hv : crossed i (collected ys w) v = true) (hi : i < 5)
    {h j} (hh : h < 22) (hj : j < 15) :
    let q := (Block.digit (v[h]?.getD 0) j : Int)-2^230
    q = quantized (ys.map fun y => ((readRow (22*i+h) y)[j]?).getD 0) w ∧ q.natAbs ≤ m := by
  simp only [crossed,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at hv
  obtain ⟨z,hz,_,read⟩ := columnAt a hk hj (22*i+h) (by omega)
  simp only [hv.2 h hh j hj,hz,Option.getD_some]
  exact read

#print axioms crossedAt
end Joint104.Literal.ControlPack
