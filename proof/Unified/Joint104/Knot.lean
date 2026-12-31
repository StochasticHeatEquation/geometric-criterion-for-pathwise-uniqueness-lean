import Std

-- Knot
namespace Joint104.Literal.Angular

def meets (j i p : Nat) : Prop :=
  i^(1000+j) * 2^(28*j) ≤ p^j * 8192^(1000+j)
instance (j i p : Nat) : Decidable (meets j i p) := by unfold meets; infer_instance

def Least (j i p : Nat) : Prop :=
  p ≤ 2^28 ∧ meets j i p ∧ ∀ q, meets j i q → p ≤ q

def accepts (j i p : Nat) : Bool :=
  decide (p ≤ 2^28) && decide (meets j i p) &&
    (p == 0 || !decide (meets j i (p-1)))

theorem least_of_accepts {j i p} (h : accepts j i p = true) : Least j i p := by
  simp only [accepts, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro q hq
  by_cases e : p ≤ q
  · exact e
  have f := Nat.pow_le_pow_left (show q ≤ p-1 by omega) j
  have g := Nat.mul_le_mul_right (8192^(1000+j)) f
  exact False.elim ((h.2.resolve_left (by omega)) (Nat.le_trans hq g))

def unpack (data i : Nat) := (data >>> (29*i)) % 2^29

def checkSlice (j start size data : Nat) : Bool :=
  (List.range size).all fun i => accepts j (start+i) (unpack data i)

structure Grid (j start size : Nat) where
  pick : Nat → Nat
  ok : ∀ i, start ≤ i → i < start+size → Least j i (pick i)

def slice (j start size data : Nat) (h : checkSlice j start size data = true) :
    Grid j start size where
  pick i := unpack data (i-start)
  ok := by
    intro i hi hi'
    have m := List.all_eq_true.mp h (i-start) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le hi] at m
    exact least_of_accepts m

def merge {j start size n} (a : Grid j start size) (b : Grid j (start+size) n) :
    Grid j start (size+n) where
  pick i := if i < start+size then a.pick i else b.pick i
  ok := by
    intro i hi hi'
    split
    · exact a.ok _ hi (by assumption)
    · exact b.ok _ (by omega) (by omega)

#print axioms least_of_accepts
#print axioms slice
#print axioms merge
end Joint104.Literal.Angular
