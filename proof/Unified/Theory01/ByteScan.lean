import Unified.Theory01.Support

namespace Theory01.Block5

/-- Little-endian literal chunks. The explicit count preserves all bytes,
including an initial or final line feed. -/
def octets : Nat → Nat → List Nat → List Nat
  | 0, _, tail => tail
  | n+1, z, tail => z % 256 :: octets n (z / 256) tail

theorem length_octets (n z : Nat) (tail : List Nat) :
    (octets n z tail).length = n + tail.length := by
  induction n generalizing z with
  | zero => simp [octets]
  | succ n ih => simp [octets, ih, Nat.succ_add]

def white (b : Nat) : Bool := b == 32 || (9 ≤ b && b ≤ 13)
def normalize (bs : List Nat) := (bs.filter fun b => !white b).map Char.ofNat

/-- A checker specialized to the actual file. LF is its only whitespace.
The normalization function above accepts the full ASCII whitespace set. -/
def matchesText : List Nat → List Char → Bool
  | [], cs => cs.isEmpty
  | b::bs, cs =>
    if b == 10 then matchesText bs cs
    else match cs with
      | [] => false
      | c::cs => b == c.toNat && 32 < b && b < 128 && matchesText bs cs

structure Spells (bs : List Nat) (cs : List Char) : Prop where
  text : normalize bs = cs
  bytes : ∀ b ∈ bs, b = 10 ∨ 32 < b ∧ b < 128

theorem sound {bs cs} (h : matchesText bs cs = true) : Spells bs cs := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨rfl,by simp⟩
    | cons => contradiction
  | cons b bs ih =>
    by_cases lf : b = 10
    · subst b
      have s := ih (cs := cs) h
      exact ⟨s.text,by simpa using s.bytes⟩
    cases cs with
    | nil => simp [matchesText,lf] at h
    | cons c cs =>
      simp [matchesText,lf] at h
      obtain ⟨⟨⟨eq,lo⟩,hi⟩,ok⟩ := h
      have s := ih ok
      have w : white b = false := by simp [white]; omega
      constructor
      · unfold normalize
        rw [List.filter_cons_of_pos (by simp [w]),List.map_cons,eq,Char.ofNat_toNat]
        exact congrArg (List.cons _) s.text
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h'
        · exact .inr ⟨lo,hi⟩
        · exact s.bytes x h'

theorem normalize_append (xs ys : List Nat) :
    normalize (xs ++ ys) = normalize xs ++ normalize ys := by
  simp [normalize]

theorem splice {a b : List Nat} {xs ys : List String}
    (l : Spells a (xs.flatMap String.toList)) (r : Spells b (ys.flatMap String.toList)) :
    Spells (a ++ b) ((xs ++ ys).flatMap String.toList) := by
  constructor
  · rw [normalize_append,l.text,r.text,List.flatMap_append]
  · intro x h
    exact (List.mem_append.mp h).elim (l.bytes x) (r.bytes x)

theorem alphabet {cs v m ns} (h : unpack cs v m = some ns) :
    ∀ c ∈ cs, ∃ k, symbol c.toNat = some k ∧ k < 62 := by
  induction cs generalizing v m ns with
  | nil => simp
  | cons c cs ih =>
    cases e : symbol c.toNat with
    | none => simp [unpack,e] at h
    | some d =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨d,e,?_⟩
        unfold symbol at e
        split at e
        · injection e; omega
        split at e
        · injection e; omega
        split at e
        · injection e; omega
        · contradiction
      by_cases hlt : d < 31
      · cases t : unpack cs 0 1 with
        | none => simp [unpack,e,hlt,t] at h
        | some z => exact ih t x hx
      · simp [unpack,e,hlt] at h
        exact ih h x hx

end Theory01.Block5
