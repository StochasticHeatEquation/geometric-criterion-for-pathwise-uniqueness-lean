import Unified.Theory01.Frame

namespace Theory01.Framing
open Panel49

/-- Input to this parser is a flat stream of integers. There is no table
of row addresses or externally given lengths. -/
def readOne : List Nat → Option (Row × List Nat)
  | [] => none
  | n :: xs => do
    if 2*n ≤ xs.length then
      let r ← sparse (xs.take (2*n)) [] (Vector.replicate 19 0)
      return (r, xs.drop (2*n))
    else none

def skipRows : Nat → List Nat → Option (List Nat)
  | 0, xs => some xs
  | i+1, xs => do
    let (_,ys) ← readOne xs
    skipRows i ys

theorem payload {s : String} {r : Row} (ok : decodeRow s = some r) :
    ∃ n zs, unpack s.toList 0 1 = some (n::zs) ∧ zs.length = 2*n ∧
      sparse zs [] (Vector.replicate 19 0) = some r ∧
      rowWords s = n::zs ∧ width s = 1+2*n ∧ (rowWords s).length = width s ∧
      0 < chars s := by
  cases e : unpack s.toList 0 1 with
  | none => simp [decodeRow,e] at ok
  | some z =>
    cases z with
    | nil => simp [decodeRow,e] at ok
    | cons n zs =>
      by_cases h : zs.length = 2*n
      · have pos : 0 < chars s := by
          unfold chars
          cases t : s.toList with
          | nil => simp [t,unpack] at e
          | cons => simp
        exact ⟨n,zs,rfl,h,by simpa [decodeRow,e,h] using ok,
          by simp [rowWords,e],by simp [width,rowWords,e],
          by simp [width,rowWords,e,h,Nat.add_comm],pos⟩
      · simp [decodeRow,e,h] at ok

theorem read_append {s : String} {r : Row} (ok : decodeRow s = some r)
    (tail : List Nat) : readOne (rowWords s ++ tail) = some (r,tail) := by
  obtain ⟨n,zs,_,len,dec,h,_⟩ := payload ok
  rw [h,List.cons_append,readOne,← len]
  simp [dec]

def Valid (ss : List String) := ∀ s ∈ ss, ∃ r, decodeRow s = some r

theorem Aligned.success {cs ss n w c} (a : Aligned cs ss n w c) : Valid ss := by
  intro s h
  exact Option.isSome_iff_exists.mp (List.all_eq_true.mp a.valid s h)

theorem Valid.rest {s ss} (h : Valid (s::ss)) : Valid ss :=
  fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem Valid.unpacked {ss} (h : Valid ss) :
    unpack (ss.flatMap String.toList) 0 1 = some (ss.flatMap rowWords) := by
  apply unpack_blocks id rowWords ss
  intro s hs
  obtain ⟨r,ok⟩ := h s hs
  obtain ⟨_,_,u,_,_,eq,_⟩ := payload ok
  exact u.trans (congrArg some eq.symm)

theorem Valid.skip {ss} (h : Valid ss) (i : Nat) (hi : i ≤ ss.length) (tail : List Nat) :
    skipRows i (ss.flatMap rowWords ++ tail) =
      some ((ss.drop i).flatMap rowWords ++ tail) := by
  induction i generalizing ss with
  | zero => simp [skipRows]
  | succ i ih =>
    cases ss with
    | nil => simp at hi
    | cons s ss =>
      obtain ⟨r,ok⟩ := h s (by simp)
      rw [List.flatMap_cons,List.append_assoc,skipRows,read_append ok]
      simpa using ih h.rest (by simpa using hi)

end Theory01.Framing
