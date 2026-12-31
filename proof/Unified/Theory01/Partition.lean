import Unified.Theory01.Global

namespace Theory01.Framing

def Covers (start : Nat → Nat) (n p i : Nat) : Prop :=
  i < n ∧ start i ≤ p ∧ p < start (i+1)

def Partitioned (start : Nat → Nat) (n size : Nat) : Prop :=
  ∀ p < size, ∃ i, Covers start n p i ∧ ∀ j, Covers start n p j → j = i

private theorem covered {f : Nat → Nat} (zero : f 0 = 0) {n p} (u : p < f n) :
    ∃ i, Covers f n p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : p < f n
    · obtain ⟨i,lt,lo,hi⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt lt,lo,hi⟩
    · exact ⟨n,Nat.lt_succ_self _,Nat.le_of_not_gt h,u⟩

theorem partition {f : Nat → Nat} {n size} (zero : f 0 = 0) (last : f n = size)
    (disjoint : ∀ {i j}, i < j → j < n → f (i+1) ≤ f j) : Partitioned f n size := by
  intro p hp
  obtain ⟨i,hi⟩ := covered zero (show p < f n by rw [last]; exact hp)
  refine ⟨i,hi,?_⟩
  intro j hj
  rcases Nat.lt_trichotomy j i with h | h | h
  · exact False.elim (Nat.not_le_of_lt hj.2.2 (Nat.le_trans (disjoint h hi.1) hi.2.1))
  · exact h
  · exact False.elim (Nat.not_le_of_lt hi.2.2 (Nat.le_trans (disjoint h hj.1) hj.2.1))

theorem wordPartition : Partitioned (wordStart rows) 12548 144620 :=
  partition exhausted.start.1 exhausted.last.1 (fun a b => (noOverlap a b).1)

theorem charPartition : Partitioned (charStart rows) 12548 656269 :=
  partition exhausted.start.2 exhausted.last.2 (fun a b => (noOverlap a b).2)

theorem choicePartition : Partitioned (fun i => 6*i) 12548 75288 :=
  partition rfl rfl (by intro i j a _; omega)

#print axioms wordPartition
#print axioms charPartition
#print axioms choicePartition
end Theory01.Framing
