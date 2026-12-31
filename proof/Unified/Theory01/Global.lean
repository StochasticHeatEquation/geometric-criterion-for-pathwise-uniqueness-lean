import Unified.Theory01.FullBlocks
import Unified.Theory01.Table
import Unified.Theory01.Positions

namespace Theory01.Framing
open Panel49

def keys := specs.map fun x => (x.1,x.2.1)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 96000000 in
theorem keyOrder : keys.Pairwise Before := ordered_sound (by decide +kernel)

theorem byGroup (i : Nat) (hi : i < 12548) : ∃ x s r, RecordAt specs rows i x s r :=
  complete.group i hi

theorem keyUnique {i x s r} (h : RecordAt specs rows i x s r)
    {j} (pos : keys[j]? = some (x.1,x.2.1)) : j = i := by
  apply unique_position keyOrder pos
  rw [keys,List.getElem?_map,h.choice]
  rfl

theorem byKey {j k} (pos : keys[j]? = some k) :
    ∃ x s r, RecordAt specs rows j x s r ∧ (x.1,x.2.1) = k ∧
      ∀ i, keys[i]? = some k → i = j := by
  obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp pos
  rw [keys,List.length_map,complete.specs] at hj
  obtain ⟨x,s,r,h⟩ := byGroup j hj
  refine ⟨x,s,r,h,?_,fun _ e => unique_position keyOrder e pos⟩
  rw [keys,List.getElem?_map,h.choice] at pos
  exact Option.some.inj pos

theorem offsets (i : Nat) (hi : i ≤ 12548) :
    wordStart rows i = wordsBefore (rows.flatMap rowWords) i ∧
    charStart rows i = charsFor (rows.flatMap String.toList)
      (wordsBefore (rows.flatMap rowWords) i) :=
  complete.success.address (complete.rows.symm ▸ hi)

theorem suffixes (i : Nat) (hi : i ≤ 12548) :
    skipRows i (rows.flatMap rowWords) =
      some ((rows.flatMap rowWords).drop (wordStart rows i)) ∧
    unpack ((rows.flatMap String.toList).drop (charStart rows i)) 0 1 =
      some ((rows.flatMap rowWords).drop (wordStart rows i)) :=
  complete.success.after (complete.rows.symm ▸ hi)

theorem separated {i j : Nat} (lt : i < j) (bound : j ≤ 12548) :
    wordStart rows i < wordStart rows j ∧ charStart rows i < charStart rows j :=
  complete.success.strict lt (complete.rows.symm ▸ bound)

theorem noOverlap {i j : Nat} (lt : i < j) (bound : j < 12548) :
    wordStart rows (i+1) ≤ wordStart rows j ∧ charStart rows (i+1) ≤ charStart rows j := by
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ j from lt) with e | u
  · rw [e]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · have h := separated u (Nat.le_of_lt bound)
    exact ⟨Nat.le_of_lt h.1,Nat.le_of_lt h.2⟩

theorem exhausted : Exhausted specs rows 12548 144620 656269 := complete.endpoints

theorem Aligned.boundary {cs ss n w c} (a : Aligned cs ss n w c) (ts : List String) :
    wordStart (ss ++ ts) n = w ∧ charStart (ss ++ ts) n = c := by
  rw [wordStart,charStart,List.take_left' a.rows]
  exact ⟨a.words,a.symbols⟩

theorem seam794 : wordStart rows 794 = 9504 ∧ charStart rows 794 = 43270 :=
  initial.boundary remainingRows

theorem seam1306 : wordStart rows 1306 = 15428 ∧ charStart rows 1306 = 70241 := by
  unfold rows remainingRows
  simp only [List.append_assoc]
  have h := seam.boundary
  simp only [List.append_assoc] at h
  exact h _

#print axioms byGroup
#print axioms exhausted
end Theory01.Framing
