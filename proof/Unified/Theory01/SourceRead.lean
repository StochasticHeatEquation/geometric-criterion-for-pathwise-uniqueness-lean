import Unified.Theory01.Verbatim

namespace Theory01.Block5
open Framing Panel49

theorem size_balance (bs : List Nat) :
    (normalize bs).length + (bs.filter white).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases w : white b <;> simp [normalize,w] at ih ⊢ <;> omega

theorem lf_only {bs cs} (h : Spells bs cs) :
    bs.filter white = bs.filter (fun b => b == 10) := by
  apply List.filter_congr
  intro b hb
  rcases h.bytes b hb with e | ⟨lo,_⟩
  · subst b; rfl
  · have w : white b = false := by simp [white]; omega
    have k : b ≠ 10 := by omega
    simp [w,k]

theorem sizes : (normalize raw).length = 656269 ∧
    (raw.filter (fun b => b == 10)).length = 6083 := by
  have n := congrArg List.length spelled.text |>.trans exhausted.symbols
  have h := size_balance raw
  rw [n,raw_size,lf_only spelled] at h
  exact ⟨n,Nat.add_left_cancel (show 656269 + _ = 656269 + 6083 from h)⟩

def integers (bs : List Nat) : Option (List Nat) := do
  let cs ← parse bs
  unpack cs 0 1

theorem digits : ∀ c ∈ normalize raw, ∃ k, symbol c.toNat = some k ∧ k < 62 := by
  rw [spelled.text]
  exact alphabet exhausted.unpacked

private theorem bindSome {α β} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

theorem unpacked : integers paragraph = some (rows.flatMap rowWords) := by
  rw [integers,parse_all,bindSome]
  exact exhausted.unpacked

/-- The unmodified Block 4 projection is supplied separately.
The Block 5 argument includes the heading, verbatim syntax and closing lines. -/
def lookup (bs : List Nat) (i : Nat) : Option (List Int × Row) := do
  let cs ← parse bs
  fetch (specs.flatMap six) cs i

theorem fromRecord {i x s r} (h : RecordAt specs rows i x s r) :
    lookup paragraph i = some (six x,r) := by
  rw [lookup,parse_all,bindSome]
  exact h.fromFlat

theorem sourceGroup (i : Nat) (hi : i < 12548) :
    ∃ x s r, RecordAt specs rows i x s r ∧ lookup paragraph i = some (six x,r) := by
  obtain ⟨x,s,r,h⟩ := byGroup i hi
  exact ⟨x,s,r,h,fromRecord h⟩

theorem sourceEnd :
    (integers paragraph).map List.length = some 144620 ∧
    (integers paragraph >>= skipRows 12548) = some [] ∧ lookup paragraph 12548 = none := by
  rw [unpacked,Option.map_some,exhausted.words,lookup,parse_all,bindSome,bindSome]
  exact ⟨rfl,exhausted.exhausted,exhausted.noNext⟩

def Identifies (f : Nat → Nat) (p : Nat) :=
  ∃ i x s r, Covers f 12548 p i ∧ (∀ j, Covers f 12548 p j → j = i) ∧
    RecordAt specs rows i x s r ∧ lookup paragraph i = some (six x,r)

theorem sourcePosition {f n} (h : Partitioned f 12548 n) (p : Nat) (hp : p < n) :
    Identifies f p := by
  obtain ⟨i,hi,unique⟩ := h p hp
  obtain ⟨x,s,r,record,read⟩ := sourceGroup i hi.1
  exact ⟨i,x,s,r,hi,unique,record,read⟩

theorem sourceChar (p : Nat) (hp : p < 656269) : Identifies (charStart rows) p :=
  sourcePosition charPartition p hp

theorem sourceWord (p : Nat) (hp : p < 144620) : Identifies (wordStart rows) p :=
  sourcePosition wordPartition p hp

#print axioms unpacked
#print axioms sourceGroup
#print axioms sourceEnd
#print axioms sourceChar
#print axioms sourceWord
end Theory01.Block5
