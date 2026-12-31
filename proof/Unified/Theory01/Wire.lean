import Unified.Theory01.ByteScan
import Unified.Theory01.Tape

namespace Theory01.Block6
open Block5

/-- Tail-recursive comparison with the literal integer projection.
All whitespace in this file is LF. A chunk can stop only between words. -/
def agrees : List Nat → List Nat → Nat → Nat → Bool
  | [], ns, _, m => ns.isEmpty && m == 1
  | b::bs, ns, v, m =>
    if b == 10 then agrees bs ns v m
    else match symbol b with
      | none => false
      | some k =>
        let w := v + (k%31)*m
        if k < 31 then
          match ns with
          | [] => false
          | n::ns => w == n && agrees bs ns 0 1
        else agrees bs ns w (m*31)

theorem ascii {b k} (h : symbol b = some k) :
    white b = false ∧ (Char.ofNat b).toNat = b ∧ b < 128 := by
  have bound : 32 < b ∧ b < 128 := by
    unfold symbol at h
    split at h
    · omega
    split at h
    · omega
    split at h
    · omega
    · contradiction
  have finite : (List.range 128).all (fun i => (Char.ofNat i).toNat == i) = true :=
    by decide +kernel
  exact ⟨by simp [white]; omega,
    eq_of_beq (List.all_eq_true.mp finite b (List.mem_range.mpr bound.2)),bound.2⟩

theorem agrees_sound {bs ns v m} (h : agrees bs ns v m = true) :
    unpack (normalize bs) v m = some ns ∧ ∀ b ∈ bs, b = 10 ∨ b < 128 := by
  induction bs generalizing ns v m with
  | nil =>
    simp [agrees] at h
    simp [normalize,unpack,h]
  | cons b bs ih =>
    by_cases lf : b = 10
    · subst b
      have u := ih (ns := ns) (v := v) (m := m) h
      exact ⟨u.1,by simpa using u.2⟩
    cases e : symbol b with
    | none => simp [agrees,lf,e] at h
    | some k =>
      obtain ⟨w,eq,lt⟩ := ascii e
      have norm : normalize (b::bs) = Char.ofNat b :: normalize bs := by
        simp [normalize,w]
      have step : (∀ a ∈ bs, a = 10 ∨ a < 128) → ∀ a ∈ b::bs, a = 10 ∨ a < 128 := by
        intro ok a ha
        rcases List.mem_cons.mp ha with rfl | g
        · exact .inr lt
        · exact ok a g
      by_cases term : k < 31
      · cases ns with
        | nil => simp [agrees,lf,e,term] at h
        | cons n ns =>
          simp [agrees,lf,e,term] at h
          have u := ih h.2
          refine ⟨?_,step u.2⟩
          simp [norm,unpack,eq,e,term,u.1,h.1]
      · simp [agrees,lf,e,term] at h
        have u := ih h
        exact ⟨by simpa [norm,unpack,eq,e,term] using u.1,step u.2⟩

structure Decode (bs ns : List Nat) : Prop where
  decoded : unpack (normalize bs) 0 1 = some ns
  bytes : ∀ b ∈ bs, b = 10 ∨ b < 128

theorem certify {bs ns} (h : agrees bs ns 0 1 = true) : Decode bs ns :=
  ⟨(agrees_sound h).1,(agrees_sound h).2⟩

theorem join {bs cs ns ms} (h : Decode bs ns) (g : Decode cs ms) :
    Decode (bs ++ cs) (ns ++ ms) := by
  constructor
  · rw [normalize_append]
    exact unpack_join (by simp) h.decoded g.decoded
  · intro b hb
    exact (List.mem_append.mp hb).elim (h.bytes b) (g.bytes b)

end Theory01.Block6
