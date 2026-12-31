import Unified.Theory01.Origins

namespace Theory01.Framing
open Panel49

/-- Independent units for the decoded tape and the source alphabet. -/
def width (s : String) := 1 + 2 * (rowWords s).headD 0
def chars (s : String) := s.toList.length
def wordStart (ss : List String) (i : Nat) := ((ss.take i).map width).sum
def charStart (ss : List String) (i : Nat) := ((ss.take i).map chars).sum

structure Aligned (cs : List ChoiceWords) (ss : List String) (n w c : Nat) : Prop where
  specs : cs.length = n
  rows : ss.length = n
  reserved : cs.all (fun x => x.2.2.2.2.2 == 0) = true
  valid : ss.all (fun s => (decodeRow s).isSome) = true
  words : (ss.map width).sum = w
  symbols : (ss.map chars).sum = c

theorem join {cs ds : List ChoiceWords} {ss ts : List String} {n w c n' w' c' : Nat}
    (a : Aligned cs ss n w c) (b : Aligned ds ts n' w' c') :
    Aligned (cs ++ ds) (ss ++ ts) (n+n') (w+w') (c+c') := by
  constructor
  · rw [List.length_append,a.specs,b.specs]
  · rw [List.length_append,a.rows,b.rows]
  · rw [List.all_append,a.reserved,b.reserved]; rfl
  · rw [List.all_append,a.valid,b.valid]; rfl
  · rw [List.map_append,List.sum_append,a.words,b.words]
  · rw [List.map_append,List.sum_append,a.symbols,b.symbols]

end Theory01.Framing
