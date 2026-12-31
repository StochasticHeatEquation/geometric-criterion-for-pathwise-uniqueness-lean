import Unified.Joint104.Addresses
import Unified.Joint104.Parallel
import Unified.Joint104.AllData

namespace Joint104.Product
open Literal Literal.Block

structure Panel where
  e : Nat
  m : Nat
  f : Nat
  n : Nat
  slices : List Slice

def Checked (i : Nat) (p : Panel) :=
  ∃ ys, Table.panels[i]? = some ys ∧
    Certified ys (Table.edits i) i (radius p.e p.m p.f p.n) p.m 0 p.slices 440

def Value (i : Nat) (v x b k : Nat) (p : Panel) :=
  ∃ g ys s, Raw.edits[i]? = some g ∧ g.Valid ∧ g.panel = i+1 ∧
    Table.panels[i]? = some ys ∧ p.slices[v*20+k]? = some s ∧ s.ws.length = 507 ∧
    (∀ w ∈ s.ws, w ≤ p.m) ∧
    let z := (terms (x*19+b) cols s.ws).sum
    let t := Table.atIndex ys (Table.index v x b k)
    t.natAbs < 2^52 ∧ t = Raw.table g v k x b z ∧
    (z-t*2^398).natAbs + (radius p.e p.m p.f p.n : Int) < (2^398 : Int)

theorem value {i : Nat} {p} (h : Checked i p)
    (v : Fin 22) (x : Fin 13) (b : Fin 19) (k : Fin 20) :
    Value i v x b k p := by
  obtain ⟨ys,found,check⟩ := h
  obtain ⟨hp,_⟩ := List.getElem?_eq_some_iff.mp found
  have ht := Table.all_panels.2 _ (List.mem_of_getElem? found)
  rw [Table.all_panels.1] at hp
  have hg : i < Raw.edits.length := by
    have L := congrArg List.length Raw.positions.1
    simp only [List.length_map,List.length_range] at L
    rw [L]; exact hp
  have eg := List.getElem?_eq_getElem hg
  obtain ⟨tag,ok,_⟩ := Raw.atPanel eg
  have hi := Table.fits_shape v.isLt x.isLt b.isLt k.isLt
  have bound := Table.every ht _ hi
  obtain ⟨s,loc,len,rest⟩ := panel_sound (e := p.e) (m := p.m) (f := p.f) (n := p.n) cols_ok check.1 check.2.1 _ hi
  obtain ⟨e,r,_⟩ := rest
  have eqr : sliceAt (Table.index v x b k) = v.val*20+k.val := by
    unfold sliceAt Table.index
    omega
  have eqi : laneAt (Table.index v x b k) = x.val*19+b.val := by
    unfold laneAt Table.index
    omega
  have addr : Table.address i (Table.index v x b k/4940)
      (Table.index v x b k%4940/380) (Table.index v x b k/20%19)
      (Table.index v x b k%20) = Table.address i v x b k := by
    unfold Table.address Table.index
    omega
  rw [eqr] at loc
  rw [eqi,addr,← Raw.transpose eg] at e
  rw [eqi] at r
  exact ⟨_,ys,s,eg,ok,tag,found,loc,len,check.2.2 s (List.mem_of_getElem? loc),bound,e,r⟩

#print axioms value
end Joint104.Product
