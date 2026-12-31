import Unified.Joint104.Wide
import Unified.Joint104.Source

namespace Joint104.Dual
open Theory01

inductive Index where
  | empty
  | node (key word : Nat) (left right : Index)

def Index.get (i : Nat) : Index → Option Nat
  | .empty => none
  | .node k word l r =>
      if i = k then some word else if i < k then l.get i else r.get i

/-- The packed representation gives each column 64 guard bits above the
96-bit biased coefficient. It is certified before it is used in a sum. -/
def matchesRow (w : Nat) (v : Row) :=
  (List.finRange 19).all fun i =>
    decide (Wide.digit w i.val < 2^96 ∧ Wide.col w i.val = v[i])

def Represents (w : Nat) (v : Row) :=
  Wide.Fits w ∧ ∀ i : Fin 19, Wide.col w i.val = v[i]

theorem represented {w v} (ok : matchesRow w v = true) : Represents w v := by
  simp only [matchesRow,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨fun i hi => (ok ⟨i,hi⟩ (List.mem_finRange _)).1,
    fun i => (ok i (List.mem_finRange _)).2⟩

structure Extra where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  codes : List Nat

def compareBand (z : Extra) (m : Band) :=
  decide (z.a = m.a ∧ z.b = m.b ∧ z.c = m.c ∧ z.d = m.d ∧
    z.codes.length = m.rows.length) &&
  (z.codes.zip m.rows).all (fun k => matchesRow k.1 k.2)

def compareDirectory (xs : List Extra) (ys : List Band) :=
  xs.length == ys.length && (xs.zip ys).all (fun k => compareBand k.1 k.2)

structure Reflects (z : Extra) (m : Band) : Prop where
  bounds : z.a = m.a ∧ z.b = m.b ∧ z.c = m.c ∧ z.d = m.d
  rows : ∀ i : Nat, ∀ v, m.rows[i]? = some v →
    ∃ w, z.codes[i]? = some w ∧ Represents w v

theorem band_sound {z m} (h : compareBand z m = true) : Reflects z m := by
  simp only [compareBand,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨a,b,c,d,n⟩,ok⟩ := h
  refine ⟨⟨a,b,c,d⟩,?_⟩
  intro i v e
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
  rw [← n] at lt
  have w := List.getElem?_eq_getElem lt
  refine ⟨_,w,represented (ok (z.codes[i],v) ?_)⟩
  exact List.mem_iff_getElem?.mpr ⟨i,List.getElem?_zip_eq_some.mpr ⟨w,e⟩⟩

theorem reflected {xs ys} (h : compareDirectory xs ys = true)
    {i : Nat} {m} (e : ys[i]? = some m) :
    ∃ z, xs[i]? = some z ∧ Reflects z m := by
  simp only [compareDirectory,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
  rw [← h.1] at lt
  have w := List.getElem?_eq_getElem lt
  exact ⟨_,w,band_sound (h.2 (xs[i],m) (List.mem_iff_getElem?.mpr
    ⟨i,List.getElem?_zip_eq_some.mpr ⟨w,e⟩⟩))⟩

#print axioms reflected
end Joint104.Dual
