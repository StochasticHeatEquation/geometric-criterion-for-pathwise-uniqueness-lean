import Unified.Theory01.Global
import Unified.Theory01.JointRecord

namespace Theory01.Panel49
open Sample

private theorem preserve {α : Type} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) (ys : List α) :
    (xs ++ ys)[i]? = some x := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left lt,h]

/-- Full-table projection. Both the ordinal and its decoded dense row
are inherited from the same Block 4/5 record. -/
theorem fullRow {s : SourceRow} (hs : s ∈ bank.rows) :
    Framing.RecordAt Framing.specs Framing.rows s.group.val (specWords s) s.packedText s.values := by
  obtain ⟨hx,ht⟩ := positions.1 s hs
  have ok := List.all_eq_true.mp rowTests s hs
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Framing.complete.project (preserve hx Framing.remainingSpecs)
    (preserve ht Framing.remainingRows) ok.1.2.2.2.2

theorem fullRowAddress {s : SourceRow} (hs : s ∈ bank.rows) :
    Framing.keys[s.group.val]? = some (useSite.box.val,s.index) ∧
    ∀ i, Framing.keys[i]? = some (useSite.box.val,s.index) → i = s.group.val := by
  have h := fullRow hs
  refine ⟨?_,fun _ e => Framing.keyUnique h e⟩
  rw [Framing.keys,List.getElem?_map,h.choice]
  rfl

theorem jointProjection :
    ∃ w : Witness, Records w ∧ Honors (project w) ∧ Complete bank (project w) ∧
      ValidReferences w ∧
      ∀ s ∈ bank.rows, Stored (project w) s ∧
        Framing.fetch (Framing.specs.flatMap Framing.six)
          (Framing.rows.flatMap String.toList) s.group.val = some (Framing.six (specWords s),s.values) ∧
        ∀ i, Framing.keys[i]? = some (useSite.box.val,s.index) → i = s.group.val := by
  obtain ⟨w,hw,hg,hc,hv,hr,_⟩ := panelWitness
  exact ⟨w,hw,hg,hc,hv,fun s hs =>
    ⟨(hr s hs).2,(fullRow hs).fromFlat,(fullRowAddress hs).2⟩⟩

#print axioms fullRow
#print axioms fullRowAddress
#print axioms jointProjection
end Theory01.Panel49
