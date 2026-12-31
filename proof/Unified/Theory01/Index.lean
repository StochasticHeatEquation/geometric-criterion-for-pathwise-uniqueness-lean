import Unified.Theory01.Offsets

namespace Theory01.Framing
open Panel49

/-- Count the source characters up to and including the k-th terminating
digit. Only the successful input case is used below. -/
def charsFor : List Char → Nat → Nat
  | [], _ => 0
  | _::_, 0 => 0
  | c::cs, k+1 =>
    if (symbol c.toNat).getD 62 < 31 then (charsFor cs k)+1
    else (charsFor cs (k+1))+1

theorem charsFor_append {xs : List Char} {ws : List Nat} {m v : Nat} (hm : 1 ≤ m)
    (h : unpack xs v m = some ws) (ys : List Char) :
    charsFor (xs ++ ys) ws.length = xs.length ∧ (ws = [] → m = 1) := by
  induction xs generalizing m v ws with
  | nil =>
    simp only [unpack] at h
    split at h
    · cases h
      cases ys <;> simp [charsFor, *]
    · contradiction
  | cons c cs ih =>
    cases e : symbol c.toNat with
    | none => simp [unpack,e] at h
    | some d =>
      by_cases b : d < 31
      · cases t : unpack cs 0 1 with
        | none => simp [unpack,e,b,t] at h
        | some z =>
          have u := (ih (by decide) t).1
          simp [unpack,e,b,t] at h
          subst ws
          simp [charsFor,e,b,u]
      · simp [unpack,e,b] at h
        have u := ih (by omega) h
        cases ws with
        | nil => have := u.2 rfl; omega
        | cons n ns => simpa [charsFor,e,b] using u.1

/-- All three addresses depend only on the original group ordinal and
the flat input, with no per-row offset argument. -/
def countAt (tape : List Nat) (i : Nat) := ((skipRows i tape).getD []).headD 0
def wordsBefore (tape : List Nat) (i : Nat) :=
  ((List.range i).map (fun j => 1 + 2 * countAt tape j)).sum

theorem Located.count {ss i s r} (l : Located ss i s r) (h : Valid ss) :
    width s = 1 + 2 * countAt (ss.flatMap rowWords) i := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp l.source
  obtain ⟨n,zs,_,_,_,hw,w,_⟩ := payload l.decoded
  simp [w,countAt,(h.after (Nat.le_of_lt hi)).1,l.wordTail,hw]

theorem Valid.address {ss} (h : Valid ss) {i} (hi : i ≤ ss.length) :
    wordStart ss i = wordsBefore (ss.flatMap rowWords) i ∧
    charStart ss i = charsFor (ss.flatMap String.toList) (wordsBefore (ss.flatMap rowWords) i) := by
  have e : wordStart ss i = wordsBefore (ss.flatMap rowWords) i := by
    induction i with
    | zero => simp [wordStart,wordsBefore]
    | succ i ih =>
      have lt : i < ss.length := hi
      obtain ⟨_,ok⟩ := h ss[i] (List.getElem_mem lt)
      have l := h.locate (List.getElem?_eq_getElem lt) ok
      rw [l.wordEnd,l.count h,ih (Nat.le_of_lt lt)]
      simp [wordsBefore,List.range_succ]
  have pre : Valid (ss.take i) := fun s hs => h s (List.mem_of_mem_take hs)
  have a := (charsFor_append (by decide) pre.unpacked ((ss.drop i).flatMap String.toList)).1
  rw [← List.flatMap_append,List.take_append_drop,h.word_length i,e] at a
  exact ⟨e,List.length_flatMap.symm.trans a.symm⟩

def six (x : ChoiceWords) : List Int :=
  [x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2]

theorem six_length (cs : List ChoiceWords) : (cs.flatMap six).length = 6 * cs.length := by
  induction cs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,
      Nat.add_comm]; rfl

theorem six_slice {cs : List ChoiceWords} {i x} (hx : cs[i]? = some x) :
    (((cs.flatMap six).drop (6*i)).take 6) = six x := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hx
  have len := six_length (cs.take i)
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)] at len
  rw [← len,cut,List.drop_eq_getElem_cons lt,eq,List.flatMap_cons]
  exact List.take_left (l₁ := six x)

end Theory01.Framing
