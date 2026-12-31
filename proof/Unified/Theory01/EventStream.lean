import Unified.Theory01.EventScan

namespace Theory01.Usage

def Stable {α} (next : List Nat → Option (α × List Nat)) :=
  ∀ {xs a ys}, next xs = some (a,ys) → ∀ tail, next (xs ++ tail) = some (a,ys ++ tail)

theorem stableMany {α} {next : List Nat → Option (α × List Nat)} (s : Stable next)
    (n : Nat) : Stable (many next n) := by
  induction n with
  | zero =>
    intro xs a ys h t
    simp [many] at h
    simp [many,← h.1,← h.2]
  | succ n ih =>
    intro xs a ys h t
    cases e : next xs with
    | none => simp [many,e] at h
    | some p =>
      obtain ⟨x,xs'⟩ := p
      cases u : many next n xs' with
      | none => simp [many,e,u] at h
      | some q =>
        obtain ⟨l,z⟩ := q
        simp [many,e,u] at h
        simp [many,s e t,ih u t,← h.1,← h.2]

theorem stablePairs (n : Nat) : Stable (readPairs n) := by
  induction n with
  | zero =>
    intro xs a ys h t
    simp [readPairs] at h
    simp [readPairs,← h.1,← h.2]
  | succ n ih =>
    intro xs a ys h t
    match xs with
    | [] | [_] => contradiction
    | j::w::xs =>
      cases u : readPairs n xs with
      | none => simp [readPairs,u] at h
      | some q =>
        obtain ⟨l,z⟩ := q
        simp [readPairs,u] at h
        simp [readPairs,ih u t,← h.1,← h.2]

theorem stableAction : Stable readAction := by
  intro xs a ys h t
  unfold readAction at h
  split at h
  · split at h
    · rename_i ok
      simp at h
      simp [readAction,ok,← h.1,← h.2]
    · contradiction
  · simp at h
    simp [readAction,← h.1,← h.2]
  · rename_i m n xs
    cases u : readPairs n xs with
    | none => simp [u] at h
    | some q =>
      obtain ⟨ps,z⟩ := q
      simp [u] at h
      simp [readAction,stablePairs n u t,← h.1,← h.2]
  · split at h
    · rename_i ok
      simp at h
      rcases ok with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [readAction,← h.1,← h.2]
    · contradiction
  · contradiction

theorem stablePanel : Stable readPanel := by
  intro xs a ys h t
  cases xs with
  | nil => contradiction
  | cons n xs => exact stableMany stableAction n h t

theorem stableBox : Stable readBox := by
  intro xs a ys h t
  match xs with
  | [] | [_] => contradiction
  | b::l::xs =>
    cases u : many readPanel 56 xs with
    | none => simp [readBox,u] at h
    | some q =>
      obtain ⟨ps,z⟩ := q
      simp [readBox,u] at h
      simp [readBox,stableMany stablePanel 56 u t,← h.1,← h.2]

/-- Consume every sparse pair in the matrix directory. Only row counts
are needed here, not the endpoints or the values of their coefficients. -/
def skipSparse : List Nat → Option (Unit × List Nat)
  | n::xs => do
    let (_,ys) ← readPairs n xs
    return ((),ys)
  | _ => none

def readMatrix : List Nat → Option (Nat × List Nat)
  | _::_::_::_::n::xs => do
    let (_,ys) ← many skipSparse n xs
    return (n,ys)
  | _ => none

theorem stableSparse : Stable skipSparse := by
  intro xs a ys h t
  match xs with
  | [] => contradiction
  | n::xs =>
    cases u : readPairs n xs with
    | none => simp [skipSparse,u] at h
    | some q =>
      obtain ⟨ps,z⟩ := q
      simp [skipSparse,u] at h
      simp [skipSparse,stablePairs n u t,h]

theorem stableMatrix : Stable readMatrix := by
  intro xs a ys h t
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => contradiction
  | _::_::_::_::n::xs =>
    cases u : many skipSparse n xs with
    | none => simp [readMatrix,u] at h
    | some q =>
      obtain ⟨ps,z⟩ := q
      simp [readMatrix,u] at h
      simp [readMatrix,stableMany stableSparse n u t,← h.1,← h.2]

def readAll : List Nat → Option (List Nat × List Data × List Nat)
  | m::xs => do
    let (counts,n::ys) ← many readMatrix m xs | none
    let (ds,zs) ← many readBox n ys
    return (counts,ds,zs)
  | [] => none

end Theory01.Usage
