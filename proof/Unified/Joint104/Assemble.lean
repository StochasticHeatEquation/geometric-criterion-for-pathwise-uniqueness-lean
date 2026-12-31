import Unified.Joint104.Replay

namespace Joint104.Dual
open Theory01.Usage Literal.Lanes

def Verified (bank : Nat → Index) (leaves : Nat → List Leaf) (d : Data) :=
  (∀ l ∈ leaves d.box, VerifiedLeaf l) ∧
  Trace (bank d.box) d.box d.base (script (leaves d.box)) none (visits d)

def Complete (bank : Nat → Index) (leaves : Nat → List Leaf) (xs : List Nat) (n : Nat) :=
  ∃ ds, many readBox n xs = some (ds,[]) ∧ ∀ d ∈ ds, Verified bank leaves d

theorem done (bank leaves) : Complete bank leaves [] 0 := ⟨[],rfl,by simp⟩

theorem more {xs b l ys n} {bank : Nat → Index} {leaves : Nat → List Leaf} (c : Checked xs b l)
    (p : (leaves b).all leafTest = true)
    (h : runBox (bank b) (leaves b) xs = true)
    (t : Complete bank leaves ys n) :
    Complete bank leaves (xs ++ ys) (n+1) := by
  obtain ⟨d,e,box,_,_⟩ := c.sound
  obtain ⟨ds,u,tail⟩ := t
  have s := stableBox e ys
  rw [List.nil_append] at s
  refine ⟨d::ds,?_,?_⟩
  · rw [many,s]
    simp [u]
  · intro x hx
    rcases List.mem_cons.mp hx with eq | mem
    · subst x
      simp only [runBox,e] at h
      unfold Verified
      rw [box]
      unfold replay at h
      rw [box] at h
      exact ⟨fun l hl => leafSound (List.all_eq_true.mp p l hl),trace h⟩
    · exact tail x mem

theorem sameBoxes {bank leaves} (h : Complete bank leaves stream 35) :
    ∀ d ∈ payload.data, Verified bank leaves d := by
  obtain ⟨ds,t,all⟩ := h
  obtain ⟨ms,r,_,_⟩ := dictionary
  have e := Option.some.inj (certified.literal.symm.trans (decode r t))
  rw [e]
  exact all

#print axioms sameBoxes
end Joint104.Dual
