import Unified.Theory01.WireBodies
import Unified.Theory01.AllUses

namespace Theory01.Block6
open Usage

/-- Parsing the paragraph uses no independently supplied boxes, panel
boundaries, multiplier lists or addresses. -/
def readParagraph (bs : List Nat) : Option (List Nat × List Data × List Nat) :=
  parseWords bs >>= readAll

private theorem read_eq {bs ns} (h : parseWords bs = some ns) :
    readParagraph bs = readAll ns := by
  rw [readParagraph,h]
  rfl

theorem reader : readParagraph paragraph = readAll original :=
  read_eq fromParagraph

theorem everyWord (i : Nat) :
    (parseWords paragraph).bind (fun ns => ns[i]?) = original[i]? := by
  rw [fromParagraph]
  rfl

theorem sourceDigits : ∀ c ∈ Block5.normalize raw, ∃ k, k < 62 ∧
    Block5.symbols[k]? = some c ∧ symbol c.toNat = some k := by
  intro c hc
  obtain ⟨k,h,lt⟩ := Block5.alphabet full.decoded c hc
  exact ⟨k,lt,Block5.symbol_index h,h⟩

/-- A single simultaneous witness. No reference above the base length
is assigned to a base row, even if its offset is a valid base index. -/
theorem references :
    ∃ ds, readParagraph paragraph = some ((List.range 67).map extra,ds,[]) ∧
      ds.length = 35 ∧ ds.map label = layout ∧ Catalog ds ∧
      ∀ d ∈ ds, d.panels.length = 56 ∧
        (∀ es ∈ d.panels, ∀ a ∈ es, ∀ p ∈ a.pairs,
          a.tag = 8 ∧ a.arg < 67 ∧ 0 < p.2 ∧
           ((p.1 < d.base ∧ ∃ i x s r, Hit (d.box,p.1) i x s r) ∨
            (d.base ≤ p.1 ∧ (d.box,p.1) ∉ Framing.keys ∧
             ∃ n, ((List.range 67).map extra)[a.arg]? = some n ∧ p.1-d.base < n))) ∧
        ∀ j < d.base, ¬ Used d j → table (d.box,j) = Vector.replicate 19 0 := by
  obtain ⟨ds,h,n,l,c⟩ := allBoxes
  refine ⟨ds,reader.trans h,n,l,c,?_⟩
  intro d hd
  have r := c.resolved d hd
  refine ⟨r.panels,?_,r.unused⟩
  intro es he a ha p hp
  obtain ⟨tag,m,pos,q⟩ := r.uses es he a ha p hp
  refine ⟨tag,m,pos,?_⟩
  rcases q with base | ⟨large,lt,miss⟩
  · exact .inl base
  · exact .inr ⟨large,miss,extra a.arg,extraAt a.arg m,lt⟩

open Framing

theorem everyChoice :
    ∃ ds, readParagraph paragraph = some ((List.range 67).map extra,ds,[]) ∧
      Catalog ds ∧ ∀ i < 12548, ∃ x s r, RecordAt specs rows i x s r ∧
        Block5.lookup Block5.paragraph i = some (six x,r) ∧ table (x.1,x.2.1) = r ∧
        ∃ d ∈ ds, d.box = x.1 ∧ Used d x.2.1 := by
  obtain ⟨ds,h,c,uses,_⟩ := exactCoverage
  exact ⟨ds,reader.trans h,c,uses⟩

#print axioms reader
#print axioms references
#print axioms everyChoice
end Theory01.Block6
