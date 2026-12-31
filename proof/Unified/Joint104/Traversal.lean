import Unified.Theory01.EventStream

namespace Joint104
open Theory01.Usage

structure Ends where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

/-- Work left in prefix order. The first amplitude decision is the only
one allowed to take a maximum. A ray remains open until its infinite end. -/
inductive Need where
  | parameter
  | amplitude (root : Bool)
  | test (size : Nat)
  | markers (remaining : Nat)
  | dual (num den : Nat)

def step (dir : List Ends) (x : Action) : List Need → Option (List Need)
  | [] => none
  | .parameter :: tail =>
    if x.tag = 0 then some (.amplitude true :: tail)
    else if x.tag = 1 ∧ (x.arg = 1 ∨ x.arg = 2) then
      some (.parameter :: .parameter :: tail)
    else none
  | .amplitude root :: tail =>
    match x.tag with
    | 2 => some (.amplitude false :: .amplitude false :: tail)
    | 3 => if root then some (.test 1 :: tail) else none
    | 4 => some (.test 8 :: tail)
    | 5 => some (.test 88 :: tail)
    | _ => none
  | .test n :: tail =>
    if x.tag = 6 ∧ x.arg = n then some (.markers n :: tail) else none
  | .markers n :: tail =>
    if x.tag = 7 ∧ n > 0 then
      some (.dual 0 1 :: (if n = 1 then tail else .markers (n-1) :: tail))
    else none
  | .dual u v :: tail => do
    if x.tag ≠ 8 then none else
      let m ← dir[x.arg]?
      if 0 < v ∧ 0 < m.b ∧ u*m.b = m.a*v then
        if m.d = 0 then
          if m.c = 0 then some tail else none
        else if m.a*m.d < m.c*m.b then some (.dual m.c m.d :: tail)
        else none
      else none

def runPanel (dir : List Ends) : List Need → PanelData → Bool
  | pending, [] => pending.isEmpty
  | pending, x::xs =>
    match step dir x pending with
    | none => false
    | some rest => runPanel dir rest xs

inductive Runs (dir : List Ends) : List Need → PanelData → Prop where
  | done : Runs dir [] []
  | event {pending rest x xs} :
      step dir x pending = some rest → Runs dir rest xs → Runs dir pending (x::xs)

theorem run_sound {dir pending xs} (h : runPanel dir pending xs = true) :
    Runs dir pending xs := by
  induction xs generalizing pending with
  | nil =>
    cases pending with
    | nil => exact .done
    | cons => contradiction
  | cons x xs ih =>
    rw [runPanel] at h
    cases e : step dir x pending with
    | none => rw [e] at h; contradiction
    | some rest => rw [e] at h; exact .event e (ih h)

def verifyBox (dir : List Ends) (xs : List Nat) :=
  match readBox xs with
  | some (d,[]) => d.panels.all (runPanel dir [.parameter])
  | _ => false

theorem box_sound {dir xs} (h : verifyBox dir xs = true) :
    ∃ d, readBox xs = some (d,[]) ∧ ∀ es ∈ d.panels, Runs dir [.parameter] es := by
  unfold verifyBox at h
  split at h
  · rename_i d e
    exact ⟨d,e,fun es he => run_sound (List.all_eq_true.mp h es he)⟩
  · contradiction

def Ordered (dir : List Ends) (xs : List Nat) (n : Nat) :=
  ∃ ds, many readBox n xs = some (ds,[]) ∧
    ∀ d ∈ ds, ∀ es ∈ d.panels, Runs dir [.parameter] es

theorem ordered_nil (dir) : Ordered dir [] 0 :=
  ⟨[],rfl,by simp⟩

theorem prepend {dir xs ys n} (ok : verifyBox dir xs = true)
    (tail : Ordered dir ys n) : Ordered dir (xs ++ ys) (n+1) := by
  obtain ⟨d,h,valid⟩ := box_sound ok
  obtain ⟨ds,t,rest⟩ := tail
  have u := stableBox h ys
  rw [List.nil_append] at u
  refine ⟨d::ds,?_,?_⟩
  · rw [many,u]
    simp [t]
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact valid
    · exact rest _ mem

#print axioms run_sound
#print axioms prepend
end Joint104
