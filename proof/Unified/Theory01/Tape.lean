import Unified.Theory01.Sampler

namespace Theory01

/-- Concatenation of successful decodings is sound even for an initial
partially accumulated integer. At the seam the left fragment must have
finished its last word. -/
theorem unpack_join {xs ys : List Char} {a b : List Nat} {v m : Nat}
    (state : 1 ≤ m ∧ (m = 1 → v = 0))
    (l : unpack xs v m = some a) (r : unpack ys 0 1 = some b) :
    unpack (xs ++ ys) v m = some (a ++ b) := by
  induction xs generalizing v m a with
  | nil =>
    simp only [unpack] at l
    split at l
    · cases l
      have hm : m = 1 := by assumption
      have hv := state.2 hm
      subst m v
      exact r
    · contradiction
  | cons c cs ih =>
    rw [List.cons_append]
    cases e : symbol c.toNat with
    | none => simp [unpack,e] at l
    | some d =>
      by_cases h : d < 31
      · cases w : unpack cs 0 1 with
        | none => simp [unpack,e,h,w] at l
        | some z =>
          have u := ih (by simp) w
          simp [unpack,e,h,w] at l
          subst a
          simp [unpack,e,h,u]
      · simp [unpack,e,h] at l
        simpa [unpack,e,h] using ih (by omega) l

theorem unpack_blocks {α : Type} (raw : α → String) (words : α → List Nat)
    (xs : List α) (ok : ∀ x ∈ xs, unpack (raw x).toList 0 1 = some (words x)) :
    unpack (xs.flatMap fun x => (raw x).toList) 0 1 = some (xs.flatMap words) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact unpack_join (by simp) (ok x (by simp)) (ih (fun y m => ok y (by simp [m])))

def Event.words : Event → List Nat
  | .leaf _ => [0]
  | .split i => [1,i.val+1]
  | .bisect => [2]
  | .maximum => [3]
  | .chord => [4]
  | .full => [5]
  | .test n => [6,n]
  | .row => [7]
  | .dual m ps => 8 :: m.val :: ps.length :: ps.flatMap (fun p => [p.1,p.2.val])

abbrev Fragment := String × Event
def tapeTest (xs : List Fragment) : Bool :=
  xs.all fun x => decide (unpack x.1.toList 0 1 = some x.2.words)

def panelBytes (header : String) (xs : List Fragment) :=
  header.toList ++ xs.flatMap fun x => x.1.toList

theorem tapeExact {xs : List Fragment} {header : String}
    (headOK : unpack header.toList 0 1 = some [xs.length]) (ok : tapeTest xs = true) :
    unpack (panelBytes header xs) 0 1 = some (xs.length :: xs.flatMap fun x => x.2.words) := by
  have h := unpack_blocks (fun x : Fragment => x.1) (fun x => x.2.words) xs
    (fun x m => of_decide_eq_true (List.all_eq_true.mp ok x m))
  exact unpack_join (by simp) headOK h

#print axioms unpack_join
#print axioms unpack_blocks
#print axioms tapeExact
end Theory01
