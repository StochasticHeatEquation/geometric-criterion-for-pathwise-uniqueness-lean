import Unified.Joint104.ControlRows
import Unified.Joint104.ParameterCut

-- SplitRoot
namespace Joint104.Literal.Parameter
open Nonzero Lanes
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def cell (xs : List (List Nat)) (h u : Nat) := atLayer (xs[h]?.getD []) u
def read (b : Box) (xs : List (List Nat)) : Tensor := fun h i k => cell xs h (i*b.nb+k)

def well (b : Box) (xs : List (List Nat)) :=
  xs.length == 22 && xs.all (fun row => row.length == b.nx*b.nb && row.all fits)

theorem proper {b xs} (w : well b xs = true) : Proper b (read b xs) := by
  simp only [well,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at w
  intro h hh i hi k hk
  have a : h < xs.length := by omega
  obtain ⟨len,f⟩ := w.2 _ (List.getElem_mem a)
  have lt : i*b.nb+k < xs[h].length := by
    have v := Nat.mul_le_mul_right b.nb hi
    rw [Nat.succ_mul] at v
    omega
  simp only [read,cell,atLayer,List.getElem?_eq_getElem a,List.getElem?_eq_getElem lt,Option.getD_some]
  exact fits_sound (f _ (List.getElem_mem lt))

def fromDot (d : Config) (r : Local.Input) (xs : List (List Nat)) (u : Nat) (vs : List Nat) :=
  shape d vs && d.weights.zipIdx.all fun a =>
    let p := Block.dot vs a.1
    let q := Block.dot vs (List.replicate vs.length 1)
    (List.range 15).all fun j =>
      decide (value (cell xs a.2 u) j = finish d r j (center p q a.1.sum vs.length j))

def Generated (d : Config) (r : Local.Input) (xs : List (List Nat)) (u : Nat) (vs : List Nat) :=
  shape d vs = true ∧ ∀ h (hh : h < d.weights.length), ∀ j < 15,
    value (cell xs h u) j = finish d r j (Nonzero.total j vs d.weights[h])

theorem fromDot_sound {d r b l xs u vs} (a : header d r b l = true)
    (h : fromDot d r xs u vs = true) : Generated d r xs u vs := by
  simp only [header,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  simp only [fromDot,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  intro k hk j hj
  have t := h.2 (d.weights[k],k) (by simp [List.mem_zipIdx_iff_getElem?,List.getElem?_eq_getElem hk]) j hj
  have w := a.2 _ (List.getElem_mem hk)
  have g := h.1
  simp only [shape,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at g
  rw [← centered (fun v hv => Block.bound (by decide : 2^231 ≤ Block.B) (g.1.2 v hv))
    (g.1.1.trans w.1.1.symm) w.1.2 (by have := g.1.1; omega) j (by omega)]
  exact t

def Batch (d : Config) (r : Local.Input) (xs : List (List Nat))
    (start : Nat) (rows : List (List Nat)) (n : Nat) :=
  rows.length = n ∧ ∀ u (hu : u < rows.length), Generated d r xs (start+u) rows[u]

theorem chunk {d r b l xs start rows n} (a : header d r b l = true)
    (q : (List.length rows == n && rows.zipIdx.all (fun p => fromDot d r xs (start+p.2) p.1)) = true) :
    Batch d r xs start rows n := by
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at q
  refine ⟨q.1,fun j hj => fromDot_sound a (q.2 (rows[j],j) ?_)⟩
  simp [List.mem_zipIdx_iff_getElem?,List.getElem?_eq_getElem hj]

theorem combine {d r xs start rows more n m}
    (a : Batch d r xs start rows n) (t : Batch d r xs (start+n) more m) :
    Batch d r xs start (rows ++ more) (n+m) := by
  refine ⟨by rw [List.length_append,a.1,t.1],?_⟩
  intro j hj
  by_cases h : j < rows.length
  · rw [List.getElem_append_left h]; exact a.2 _ h
  · rw [List.getElem_append_right (by omega)]
    have v := a.1
    rw [show start+j = start+n+(j-rows.length) by omega]
    exact t.2 _ (by rw [List.length_append] at hj; omega)
#print axioms fromDot_sound
end Joint104.Literal.Parameter

namespace Joint104.Literal.Parameter
open Lanes
theorem both {b p xs l u} (ok : well b xs = true)
    (left : atEnd b p 0 (child b true false (read b xs)) l = true)
    (right : atEnd b p 1 (child b true true (read b xs)) u = true) :
    ∀ j < 15,
      Terminal b p 0 j (scalarChild b true false (project j (read b xs))) l ∧
      Terminal b p 1 j (scalarChild b true true (project j (read b xs))) u := by
  intro j hj
  have h := proper ok
  have ag : Agrees b j (read b xs) (project j (read b xs)) :=
    fun _ _ _ _ _ _ => rfl
  exact ⟨endpoint (descend h ag hj true false) hj left,
    endpoint (descend h ag hj true true) hj right⟩
#print axioms both
end Joint104.Literal.Parameter
