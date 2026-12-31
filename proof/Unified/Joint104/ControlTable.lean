import Unified.Joint104.ReadTable
import Unified.Joint104.TableGuard
import Unified.Joint104.ScalarPanel

namespace Joint104.Control
open Literal Literal.ControlPack Literal.Nonzero Literal.Lanes

def Consumed (start i : Nat) (raw : List (List Nat)) :=
  ∀ h : Fin 22, ∀ x : Fin 13, ∀ b : Fin 19, ∀ k : Fin 20,
    ∃ g ys, Raw.edits[start+i]? = some g ∧ g.Valid ∧ g.panel = start+i+1 ∧
      Cell start i h x b k raw ys ∧
      let z := (Product.centerTerms (start+i) h k (x.val*19+b.val)).sum
      let t := Table.atIndex ys (Table.index h x b k)
      t.natAbs < 2^52 ∧ t = Raw.table g h k x b z ∧
      (z-t*2^398).natAbs + (Product.exactError (start+i) : Int) < (2^398 : Int)

theorem consumed {start i raw} (g : Input start raw) (hi : i < 5) (hp : start+i < 55) :
    Consumed start i raw := by
  intro h x b k
  obtain ⟨e,ys,loc,ok,label,table,rest⟩ := Product.strictTable ⟨start+i,hp⟩ h x b k
  exact ⟨e,ys,loc,ok,label,sameAddress g table hi h.isLt x.isLt b.isLt k.isLt,rest⟩

def FromTable (b : Box) (r : Local.Input) (d : Data) (ls : List Leaf) (p : Nat) :=
  ∃ start i raw basis rows cfg,
    start % 5 = 0 ∧ i < 5 ∧ p = start+i+1 ∧ Consumed start i raw ∧
    Products start d raw basis (b.nx*b.nb) ∧
    sameGrid d raw basis (b.nx*b.nb) i rows = true ∧
    configCharges d raw basis (b.nx*b.nb) cfg ∧ Converts cfg ∧
    (∃ l, header cfg r b l = true) ∧
    ∀ j < 15, ∃ x, FinalValue b r cfg rows j x ∧ Output b ls p j x

theorem fromTable {b r d ls p} (h : PositivePanel b r d ls p) (u : p ≤ 55) :
    FromTable b r d ls p := by
  obtain ⟨start,i,raw,basis,rows,cfg,divisible,hi,hp,g,rest⟩ := h
  exact ⟨start,i,raw,basis,rows,cfg,divisible,hi,hp,consumed g.table hi (by omega),g,rest⟩

#print axioms consumed
#print axioms fromTable
end Joint104.Control
