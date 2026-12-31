import Unified.Theory01.EventScan
import Unified.Theory01.SourceRead

namespace Theory01.Usage
open Framing

theorem bits_iff {α : Type} (f : α → Nat) (xs : List α) (j : Nat) :
    (bits f xs).testBit j = true ↔ ∃ x ∈ xs, (f x).testBit j = true := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true,ih]
    simp [List.mem_cons,or_and_right,exists_or]

theorem entry_iff (l : Nat) (p : Pair) (j : Nat) :
    (entry l p).testBit j = true ↔ p.1 = j ∧ j < l ∧ 0 < p.2 := by
  unfold entry
  split <;> simp [Nat.testBit_two_pow] <;> omega

theorem key_iff (b j : Nat) :
    (keyBits b).testBit j = true ↔ (b,j) ∈ keys := by
  rw [keyBits,bits_iff]
  constructor
  · rintro ⟨⟨x,y⟩,h,e⟩
    by_cases hxb : x = b
    · simp [hxb,Nat.testBit_two_pow] at e
      subst x y
      exact h
    · simp [hxb] at e
  · intro h
    exact ⟨(b,j),h,by simp⟩

/-- Quantification includes every panel and every event in its input order.
A reference at or above the base length is deliberately not a base use. -/
def Used (d : Data) (j : Nat) :=
  ∃ es ∈ d.panels, ∃ a ∈ es, ∃ p ∈ a.pairs, p.1 = j ∧ j < d.base ∧ 0 < p.2

theorem used_iff (d : Data) (j : Nat) :
    (usedBits d).testBit j = true ↔ Used d j := by
  simp only [usedBits,Used,bits_iff,entry_iff]

theorem many_length {α} {next : List Nat → Option (α × List Nat)} {n xs ys es}
    (h : many next n xs = some (es,ys)) : es.length = n := by
  induction n generalizing xs es with
  | zero => simp [many] at h; simp [← h.1]
  | succ n ih =>
    cases a : next xs with
    | none => simp [many,a] at h
    | some z =>
      obtain ⟨e,t⟩ := z
      cases b : many next n t with
      | none => simp [many,a,b] at h
      | some r =>
        obtain ⟨as',u⟩ := r
        simp [many,a,b] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [ih b]

theorem panel_count {xs d t} (ok : readBox xs = some (d,t)) : d.panels.length = 56 := by
  match xs with
  | [] | [_] => contradiction
  | b::l::xs =>
    cases p : many readPanel 56 xs with
    | none => simp [readBox,p] at ok
    | some z =>
      obtain ⟨ps,ys⟩ := z
      simp [readBox,p] at ok
      rw [← ok.1]
      exact many_length p

structure CoversBox (d : Data) : Prop where
  panels : d.panels.length = 56
  legalPairs : valid d = true
  coverage : ∀ j, Used d j ↔ (d.box,j) ∈ keys

theorem Checked.sound {xs b l} (h : Checked xs b l) :
    ∃ d, readBox xs = some (d,[]) ∧ d.box = b ∧ d.base = l ∧ CoversBox d := by
  cases e : readBox xs with
  | none => simp [Checked,inspect,e] at h
  | some q =>
    obtain ⟨d,tail⟩ := q
    cases tail with
    | cons => simp [Checked,inspect,e] at h
    | nil =>
      by_cases v : valid d = true
      · simp [Checked,inspect,e,v] at h
        refine ⟨d,rfl,h.1,h.2.1,panel_count e,v,?_⟩
        intro j
        rw [← used_iff,← key_iff,h.1,h.2.2]
      · simp [Checked,inspect,e,v] at h

/-- A single total base table. Its value depends only on (box,index),
never on a panel, an interval or a choice of event proof. -/
noncomputable def table (k : Pair) : Row :=
  if h : k ∈ keys then
    ((Block5.lookup Block5.paragraph (List.getElem?_of_mem h).choose).map Prod.snd).getD
      (Vector.replicate 19 0)
  else Vector.replicate 19 0

structure Hit (k : Pair) (i : Nat) (x : Panel49.ChoiceWords) (s : String) (r : Row) : Prop where
  key : keys[i]? = some k
  unique : ∀ j, keys[j]? = some k → j = i
  record : RecordAt specs rows i x s r
  address : (x.1,x.2.1) = k
  source : Block5.lookup Block5.paragraph i = some (six x,r)
  value : table k = r

theorem hit {k : Pair} (m : k ∈ keys) : ∃ i x s r, Hit k i x s r := by
  let i := (List.getElem?_of_mem m).choose
  have hi : keys[i]? = some k := (List.getElem?_of_mem m).choose_spec
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hi
  rw [keys,List.length_map,complete.specs] at lt
  obtain ⟨x,s,r,record,src⟩ := Block5.sourceGroup i lt
  have addr : (x.1,x.2.1) = k := by
    have h := hi
    rw [keys,List.getElem?_map,record.choice] at h
    exact Option.some.inj h
  refine ⟨i,x,s,r,hi,fun j e => keyUnique record (addr.symm ▸ e),record,addr,src,?_⟩
  rw [table,dite_eq_left m]
  change ((Block5.lookup Block5.paragraph i).map Prod.snd).getD _ = _
  rw [src]
  rfl

theorem CoversBox.zero {d} (c : CoversBox d) {j} (_ : j < d.base) (unused : ¬ Used d j) :
    table (d.box,j) = Vector.replicate 19 0 := by
  rw [table,dite_eq_right (fun m => unused ((c.coverage j).mpr m))]

theorem CoversBox.reference {d} (c : CoversBox d) {es a p}
    (panel : es ∈ d.panels) (event : a ∈ es) (pair : p ∈ a.pairs) :
    a.tag = 8 ∧ a.arg < 67 ∧ 0 < p.2 ∧
      ((p.1 < d.base ∧ ∃ i x s r, Hit (d.box,p.1) i x s r) ∨
       (d.base ≤ p.1 ∧ p.1-d.base < extra a.arg ∧ (d.box,p.1) ∉ keys)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp c.legalPairs es panel) a event
  by_cases tag : a.tag = 8
  · simp only [legal,tag,beq_self_eq_true,ite_true,Bool.and_eq_true,decide_eq_true_eq,
      List.all_eq_true] at h
    obtain ⟨pos,lt⟩ := h.2 p pair
    refine ⟨tag,h.1,pos,?_⟩
    by_cases small : p.1 < d.base
    · exact .inl ⟨small,hit ((c.coverage _).mp ⟨es,panel,a,event,p,pair,rfl,small,pos⟩)⟩
    · refine .inr ⟨by omega,by omega,fun m => ?_⟩
      obtain ⟨_,_,_,_,_,_,_,bad,_⟩ := (c.coverage _).mpr m
      exact small bad
  · simp [legal,tag] at h
    simp [h] at pair

end Theory01.Usage
