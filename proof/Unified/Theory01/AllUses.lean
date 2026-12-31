import Unified.Theory01.AllBoxes
import Unified.Theory01.ByteLink

namespace Theory01.Usage
open Framing

set_option maxRecDepth 90000 in
set_option maxHeartbeats 64000000 in
theorem boxesOfKeys : ∀ k ∈ keys, 1 ≤ k.1 ∧ k.1 ≤ 36 ∧ k.1 ≠ 9 := by
  have h : keys.all (fun k => decide (1 ≤ k.1 ∧ k.1 ≤ 36 ∧ k.1 ≠ 9)) = true :=
    by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

theorem table_eq {i x s r} (h : RecordAt specs rows i x s r) :
    table (x.1,x.2.1) = r := by
  have atKey : keys[i]? = some (x.1,x.2.1) := by
    rw [keys,List.getElem?_map,h.choice]
    rfl
  have mem := List.mem_of_getElem? atKey
  have e := keyUnique h (List.getElem?_of_mem mem).choose_spec
  rw [table,dite_eq_left mem,e,Block5.fromRecord h]
  rfl

/-- Converse coverage, including the possibility that a putative key
might have referred to a box absent from the directory. -/
theorem Catalog.everyGroup {ds} (c : Catalog ds) (i : Nat) (hi : i < 12548) :
    ∃ x s r, RecordAt specs rows i x s r ∧
      Block5.lookup Block5.paragraph i = some (six x,r) ∧ table (x.1,x.2.1) = r ∧
      ∃ d ∈ ds, d.box = x.1 ∧ Used d x.2.1 := by
  obtain ⟨x,s,r,rec',src⟩ := Block5.sourceGroup i hi
  have pos : keys[i]? = some (x.1,x.2.1) := by
    rw [keys,List.getElem?_map,rec'.choice]
    rfl
  have m := List.mem_of_getElem? pos
  obtain ⟨d,hd,b,res,_⟩ := c.forBox ⟨x.1,boxesOfKeys _ m⟩
  change d.box = x.1 at b
  exact ⟨x,s,r,rec',src,table_eq rec',d,hd,b,(res.coverage _).mpr (by rw [b]; exact m)⟩

/-- No positivity or coverage assumption is made about the actual events.
The same input list and same table serve all groups and all panels. -/
theorem exactCoverage :
    ∃ ds, readAll original = some ((List.range 67).map extra,ds,[]) ∧ Catalog ds ∧
      (∀ i < 12548, ∃ x s r, RecordAt specs rows i x s r ∧
        Block5.lookup Block5.paragraph i = some (six x,r) ∧ table (x.1,x.2.1) = r ∧
        ∃ d ∈ ds, d.box = x.1 ∧ Used d x.2.1) ∧
      ∀ d ∈ ds, ∀ j < d.base, ¬ Used d j → table (d.box,j) = Vector.replicate 19 0 := by
  obtain ⟨ds,h,_,_,c⟩ := allBoxes
  exact ⟨ds,h,c,c.everyGroup,fun d m => (c.resolved d m).unused⟩

open Panel49 Sample

theorem jointTable :
    ∃ ds, readAll original = some ((List.range 67).map extra,ds,[]) ∧ Catalog ds ∧
      ∃ w : Witness, Records w ∧ Honors (project w) ∧ Complete bank (project w) ∧
        ValidReferences w ∧ ∀ s ∈ bank.rows, Stored (project w) s ∧
          table (useSite.box.val,s.index) = s.values ∧
          Block5.lookup Block5.paragraph s.group.val = some (six (specWords s),s.values) := by
  obtain ⟨ds,h,_,_,c⟩ := allBoxes
  obtain ⟨w,wr,wh,wc,wv,ws⟩ := Block5.jointSource
  exact ⟨ds,h,c,w,wr,wh,wc,wv,fun s hs => ⟨(ws s hs).1,table_eq (fullRow hs),(ws s hs).2.1⟩⟩

#print axioms exactCoverage
#print axioms jointTable
end Theory01.Usage
