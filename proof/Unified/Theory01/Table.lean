import Unified.Theory01.Index

namespace Theory01.Framing
open Panel49

/-- Decode an ordinal directly from the two flat blocks. The record
has six signed fields and a dense 19-vector reconstructed from Block 5. -/
def fetch (b4 : List Int) (b5 : List Char) (i : Nat) : Option (List Int × Row) := do
  let tape ← unpack b5 0 1
  let rest ← skipRows i tape
  let (r,_) ← readOne rest
  return (((b4.drop (6*i)).take 6), r)

structure RecordAt (cs : List ChoiceWords) (ss : List String) (i : Nat)
    (x : ChoiceWords) (s : String) (r : Row) : Prop extends Located ss i s r where
  choice : cs[i]? = some x
  reserved : x.2.2.2.2.2 = 0
  choiceSlice : (((cs.flatMap six).drop (6*i)).take 6) = six x
  wordOffset : wordStart ss i = wordsBefore (ss.flatMap rowWords) i
  charOffset : charStart ss i = charsFor (ss.flatMap String.toList)
    (wordsBefore (ss.flatMap rowWords) i)
  wordSlice : (((ss.flatMap rowWords).drop (wordStart ss i)).take (width s)) = rowWords s
  charSlice : (((ss.flatMap String.toList).drop (charStart ss i)).take (chars s)) = s.toList
  fromFlat : fetch (cs.flatMap six) (ss.flatMap String.toList) i = some (six x,r)

theorem Aligned.project {cs ss n w c} (a : Aligned cs ss n w c)
    {i x s r} (hx : cs[i]? = some x) (hs : ss[i]? = some s) (ok : decodeRow s = some r) :
    RecordAt cs ss i x s r := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hs
  have l := a.success.locate hs ok
  have e := a.success.address (Nat.le_of_lt lt)
  refine ⟨l,hx,?_,six_slice hx,e.1,e.2,?_,?_,?_⟩
  · exact eq_of_beq (List.all_eq_true.mp a.reserved x (List.mem_of_getElem? hx))
  · obtain ⟨_,_,_,_,_,_,_,len,_⟩ := payload ok
    rw [l.wordTail,← len,List.take_left]
  · rw [l.charTail,chars,List.take_left]
  · unfold fetch
    rw [a.success.unpacked,six_slice hx]
    simp [(a.success.after (Nat.le_of_lt lt)).1,l.wordTail,read_append ok]

theorem Aligned.group {cs ss n w c} (a : Aligned cs ss n w c)
    (i : Nat) (hi : i < n) : ∃ x s r, RecordAt cs ss i x s r := by
  have ci : i < cs.length := by rw [a.specs]; exact hi
  have si : i < ss.length := by rw [a.rows]; exact hi
  obtain ⟨r,ok⟩ := a.success ss[i] (List.getElem_mem si)
  exact ⟨cs[i],ss[i],r,a.project (List.getElem?_eq_getElem ci) (List.getElem?_eq_getElem si) ok⟩

structure Exhausted (cs : List ChoiceWords) (ss : List String) (n w c : Nat) : Prop where
  specs : (cs.flatMap six).length = 6*n
  words : (ss.flatMap rowWords).length = w
  symbols : (ss.flatMap String.toList).length = c
  start : wordStart ss 0 = 0 ∧ charStart ss 0 = 0
  last : wordStart ss n = w ∧ charStart ss n = c
  calculated : wordsBefore (ss.flatMap rowWords) n = w ∧ charsFor (ss.flatMap String.toList) w = c
  unpacked : unpack (ss.flatMap String.toList) 0 1 = some (ss.flatMap rowWords)
  suffix : ∀ tail, skipRows n (ss.flatMap rowWords ++ tail) = some tail
  exhausted : skipRows n (ss.flatMap rowWords) = some []
  noNext : fetch (cs.flatMap six) (ss.flatMap String.toList) n = none

theorem Aligned.endpoints {cs ss n w c} (a : Aligned cs ss n w c) :
    Exhausted cs ss n w c := by
  have len := a.rows
  subst n
  have ew : wordStart ss ss.length = w := by rw [wordStart,List.take_length,a.words]
  have ec : charStart ss ss.length = c := by rw [charStart,List.take_length,a.symbols]
  obtain ⟨x,y⟩ := a.success.address (Nat.le_refl ss.length)
  rw [ew] at x
  rw [ec,← x] at y
  have suffix (tail : List Nat) : skipRows ss.length (ss.flatMap rowWords ++ tail) = some tail :=
    by simpa using a.success.skip ss.length (Nat.le_refl _) tail
  have done : skipRows ss.length (ss.flatMap rowWords) = some [] := by simpa using suffix []
  refine ⟨by rw [six_length,a.specs],?_,List.length_flatMap.trans a.symbols,by simp [wordStart,charStart],
    ⟨ew,ec⟩,⟨x.symm,y.symm⟩,a.success.unpacked,suffix,done,?_⟩
  · have t := a.success.word_length ss.length
    rw [List.take_length,ew] at t
    exact t
  · simp [fetch,a.success.unpacked,done,readOne]

end Theory01.Framing
