import Unified.Joint104.SplitBatch
import Unified.Joint104.Repack

namespace Joint104.Literal.Parameter
open Lanes Nonzero

def rootCell (d : Config) (r : Local.Input) (vs ws : List Nat) :=
  let p := Block.dot vs ws
  let q := Block.dot vs (List.replicate vs.length 1)
  (List.range 15).foldr (fun j tail =>
    let a := finish d r j (center p q ws.sum vs.length j)
    (a + bias).toNat + (tail <<< 64)) 0

def matrix (d : Config) (r : Local.Input) (rows : List (List Nat)) :=
  d.weights.map fun w => rows.map fun v => rootCell d r v w

def checkSplit (b : Box) (p : Nat) (r : Local.Input) (l u : Leaf)
    (d : Config) (rows : List (List Nat)) :=
  let xs := matrix d r rows
  let t := read b xs
  header d r b l && well b xs &&
    (rows.length == b.nx*b.nb && rows.zipIdx.all (fun z => fromDot d r xs (0+z.2) z.1)) &&
    atEnd b p 0 (child b true false t) l && atEnd b p 1 (child b true true t) u

def Endpoints (b : Box) (p : Nat) (r : Local.Input) (l u : Leaf)
    (d : Config) (rows xs : List (List Nat)) :=
  header d r b l = true ∧ Batch d r xs 0 rows (b.nx*b.nb) ∧
    ∀ j < 15,
      Terminal b p 0 j (scalarChild b true false (project j (read b xs))) l ∧
      Terminal b p 1 j (scalarChild b true true (project j (read b xs))) u

theorem splitFromRows {b p r l u d rows} (h : checkSplit b p r l u d rows = true) :
    Endpoints b p r l u d rows (matrix d r rows) := by
  simp only [checkSplit,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨head,w⟩,a⟩,first⟩,last⟩ := h
  exact ⟨head,chunk head (by simpa only [Bool.and_eq_true] using a),both w first last⟩

theorem rootEntry {b p r l u d rows xs} (h : Endpoints b p r l u d rows xs)
    {j i k a} (hj : j < 15) (hi : i < b.nx) (hk : k < b.nb) (ha : a < 22) :
    ∃ v w, rows[i*b.nb+k]? = some v ∧ d.weights[a]? = some w ∧
      project j (read b xs) a i k = finish d r j (Nonzero.total j v w) := by
  obtain ⟨head,⟨length,generated⟩,_⟩ := h
  simp only [header,Bool.and_eq_true,beq_iff_eq] at head
  have hw : a < d.weights.length := by rw [head.1.2]; exact ha
  have bound : i*b.nb+k < rows.length := by
    rw [length]
    have z := Nat.mul_le_mul_right b.nb (show i+1 ≤ b.nx from hi)
    rw [Nat.succ_mul] at z
    omega
  refine ⟨_,_,List.getElem?_eq_getElem bound,List.getElem?_eq_getElem hw,?_⟩
  simpa only [project,read,Nat.zero_add] using (generated _ bound).2 a hw j hj

#print axioms splitFromRows
#print axioms rootEntry
end Joint104.Literal.Parameter
