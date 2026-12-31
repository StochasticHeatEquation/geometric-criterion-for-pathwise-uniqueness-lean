import Unified.Theory01.Sequential

namespace Theory01.Framing
open Panel49

theorem cut {α β} (f : α → List β) (xs : List α) (i : Nat) :
    (xs.flatMap f).drop ((xs.take i).flatMap f).length = (xs.drop i).flatMap f := by
  have e : xs.flatMap f = (xs.take i).flatMap f ++ (xs.drop i).flatMap f := by
    rw [← List.flatMap_append,List.take_append_drop]
  rw [e,List.drop_left]

theorem Valid.word_length {ss} (h : Valid ss) (i : Nat) :
    ((ss.take i).flatMap rowWords).length = wordStart ss i := by
  rw [List.length_flatMap,wordStart]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  obtain ⟨_,ok⟩ := h s (List.mem_of_mem_take hs)
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := payload ok
  exact eq

theorem Valid.after {ss} (h : Valid ss) {i} (hi : i ≤ ss.length) :
    skipRows i (ss.flatMap rowWords) = some ((ss.flatMap rowWords).drop (wordStart ss i)) ∧
    unpack ((ss.flatMap String.toList).drop (charStart ss i)) 0 1 =
      some ((ss.flatMap rowWords).drop (wordStart ss i)) := by
  have c : ((ss.take i).flatMap String.toList).length = charStart ss i := List.length_flatMap
  rw [← h.word_length i,cut,← c,cut]
  exact ⟨by simpa using h.skip i hi [],
    Valid.unpacked (ss := ss.drop i) (fun s hs => h s (List.mem_of_mem_drop hs))⟩

/-- The same group in the two source tapes and the sequential parser.
The suffix returned by the parser is exactly the start of the following group. -/
structure Located (ss : List String) (i : Nat) (s : String) (r : Row) : Prop where
  source : ss[i]? = some s
  decoded : decodeRow s = some r
  frame : ∃ n zs, unpack s.toList 0 1 = some (n::zs) ∧ zs.length = 2*n ∧
    sparse zs [] (Vector.replicate 19 0) = some r ∧ width s = 1+2*n
  wordEnd : wordStart ss (i+1) = wordStart ss i + width s
  charEnd : charStart ss (i+1) = charStart ss i + chars s
  wordTail : (ss.flatMap rowWords).drop (wordStart ss i) =
    rowWords s ++ (ss.flatMap rowWords).drop (wordStart ss (i+1))
  charTail : (ss.flatMap String.toList).drop (charStart ss i) =
    s.toList ++ (ss.flatMap String.toList).drop (charStart ss (i+1))
  sequential : (skipRows i (ss.flatMap rowWords) >>= readOne) =
    some (r, (ss.flatMap rowWords).drop (wordStart ss (i+1)))

theorem Valid.locate {ss} (h : Valid ss) {i s r} (hs : ss[i]? = some s)
    (ok : decodeRow s = some r) : Located ss i s r := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hs
  obtain ⟨n,zs,u,len,dec,_,w,_⟩ := payload ok
  have d := List.drop_eq_getElem_cons lt
  rw [eq] at d
  have wt : (ss.flatMap rowWords).drop (wordStart ss i) =
      rowWords s ++ (ss.flatMap rowWords).drop (wordStart ss (i+1)) := by
    rw [← h.word_length i,← h.word_length (i+1),cut,cut,d,List.flatMap_cons]
  refine ⟨hs,ok,⟨n,zs,u,len,dec,w⟩,?_,?_,wt,?_,?_⟩
  · simp [wordStart,List.take_succ_eq_append_getElem lt,eq]
  · simp [charStart,List.take_succ_eq_append_getElem lt,eq]
  · have c (j : Nat) : ((ss.take j).flatMap String.toList).length = charStart ss j :=
      List.length_flatMap
    rw [← c i,← c (i+1),cut,cut,d,List.flatMap_cons]
  · rw [(h.after (Nat.le_of_lt lt)).1,wt]
    exact read_append ok _

theorem Valid.strict {ss} (h : Valid ss) {i j : Nat} (lt : i < j) (bound : j ≤ ss.length) :
    wordStart ss i < wordStart ss j ∧ charStart ss i < charStart ss j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj : j < ss.length := bound
    obtain ⟨r,ok⟩ := h ss[j] (List.getElem_mem hj)
    have loc := h.locate (List.getElem?_eq_getElem hj) ok
    obtain ⟨_,_,_,_,_,_,w,_,pos⟩ := payload ok
    rw [loc.wordEnd,loc.charEnd,w]
    by_cases e : i = j
    · subst i; omega
    · have prev := ih (by omega) (by omega)
      omega

end Theory01.Framing
