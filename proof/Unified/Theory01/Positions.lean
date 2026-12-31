import Unified.Theory01.PanelLink
import Unified.Theory01.Origins

namespace Theory01.Panel49
open Sample
set_option maxRecDepth 32000
set_option maxHeartbeats 32000000

abbrev Pair := Nat × Nat
def Before (x y : Pair) := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2
instance (x y) : Decidable (Before x y) := by unfold Before; infer_instance

def ordered : List Pair → Bool
  | x::y::xs => decide (Before x y) && ordered (y::xs)
  | _ => true

theorem ordered_sound {xs : List Pair} (ok : ordered xs = true) :
    xs.Pairwise Before := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at ok
      have q := ih ok.2
      refine List.pairwise_cons.mpr ⟨?_,q⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | ht
      · exact ok.1
      · have b := (List.pairwise_cons.mp q).1 z ht
        have a := ok.1
        unfold Before at a b ⊢
        omega

theorem unique_position {xs : List Pair} (h : xs.Pairwise Before)
    {i j : Nat} {k : Pair} (a : xs[i]? = some k) (b : xs[j]? = some k) : i = j := by
  obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,ej⟩ := List.getElem?_eq_some_iff.mp b
  have no : ¬ Before k k := by simp [Before]
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have e := List.pairwise_iff_getElem.mp h i j hi hj lt
    rw [ei,ej] at e
    exact False.elim (no e)
  · exact eq
  · have e := List.pairwise_iff_getElem.mp h j i hj hi gt
    rw [ei,ej] at e
    exact False.elim (no e)

def addresses := choices.map fun x => (x.1,x.2.1)
def specWords (s : SourceRow) : ChoiceWords :=
  (useSite.box.val,s.index,match s.spec.family with
    | none => -1
    | some f => Int.ofNat f,s.spec.ordinal,s.spec.shift,0)

def rowAt (s : SourceRow) : Prop :=
  choices[s.group.val]? = some (specWords s) ∧
  rawRows[s.group.val]? = some s.packedText

def angleAt (e : Entry) : Prop :=
  angleKeys[e.index.val]? = some (e.key.1.val,e.key.2)

instance (s) : Decidable (rowAt s) := by unfold rowAt; infer_instance
instance (e) : Decidable (angleAt e) := by unfold angleAt; infer_instance

theorem literalOrder : angleKeys.Pairwise Before ∧ addresses.Pairwise Before :=
  ⟨ordered_sound (by decide +kernel),ordered_sound (by decide +kernel)⟩

theorem positions :
    (∀ s ∈ bank.rows, rowAt s) ∧
    (∀ e ∈ bank.angles ++ segment, angleAt e) := by
  have check : bank.rows.all (fun s => decide (rowAt s)) = true ∧
      (bank.angles ++ segment).all (fun e => decide (angleAt e)) = true := by
    decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using check

theorem rowAddress {s : SourceRow} (hs : s ∈ bank.rows) :
    rawRows[s.group.val]? = some s.packedText ∧
    ∀ i, addresses[i]? = some (useSite.box.val,s.index) → i = s.group.val := by
  obtain ⟨pos,raw⟩ := positions.1 s hs
  refine ⟨raw,fun i h => unique_position literalOrder.2 h ?_⟩
  rw [addresses,List.getElem?_map,pos]
  rfl

theorem angleAddress {e : Entry} (he : e ∈ bank.angles ++ segment) :
    ∀ i, angleKeys[i]? = some (e.key.1.val,e.key.2) → i = e.index.val :=
  fun _ h => unique_position literalOrder.1 h (positions.2 e he)

#print axioms ordered_sound
#print axioms unique_position
#print axioms literalOrder
#print axioms positions
#print axioms rowAddress
#print axioms angleAddress
end Theory01.Panel49
