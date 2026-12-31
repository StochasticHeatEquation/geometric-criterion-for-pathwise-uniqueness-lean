import Unified.Joint104.Bridge

namespace Joint104.Dual
open Theory01 Theory01.Usage

def multiplier (j : Nat) : List Pair → Nat
  | [] => 0
  | w :: ws => (if w.1 = j then w.2 else 0) + multiplier j ws

theorem absent (j : Nat) {ws : List Pair} (h : ∀ w ∈ ws, w.1 ≠ j) :
    multiplier j ws = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hx := h w List.mem_cons_self
    have hy := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp [multiplier,hx,hy]

def totalByIndex (f : Nat → Int) (ws : List Pair) : Nat → Int
  | 0 => 0
  | n+1 => totalByIndex f ws n + multiplier n ws * f n

theorem zeroTotal (f : Nat → Int) (n) : totalByIndex f [] n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [totalByIndex,multiplier,ih]

theorem addWeight (f : Nat → Int) (n : Nat) (w : Pair) (ws : List Pair) :
    totalByIndex f (w :: ws) n =
      (if w.1 < n then w.2 * f w.1 else 0) + totalByIndex f ws n := by
  induction n with
  | zero => simp [totalByIndex]
  | succ n ih =>
    simp only [totalByIndex,ih,multiplier,Int.natCast_add,Int.add_mul]
    by_cases eq : w.1 = n
    · subst n
      simp only [Nat.lt_irrefl,ite_false,ite_true,Nat.lt_succ_self]
      omega
    · by_cases lt : w.1 < n
      · simp [eq,lt,Nat.lt_succ_of_lt lt,Int.add_assoc]
      · have h : ¬ w.1 < n+1 := by omega
        simp [eq,lt,h]

noncomputable def coefficient (d : Data) (m : Band) (i : Fin 19) (j : Nat) :=
  ((combined d m j).getD (Vector.replicate 19 0))[i]

theorem grouped (d : Data) (m : Band) (i : Fin 19) {ws : List Pair}
    (valid : ∀ w ∈ ws, w.1 < d.base+m.rows.length) :
    actual d m i ws = totalByIndex (coefficient d m i) ws (d.base+m.rows.length) := by
  induction ws with
  | nil => exact (zeroTotal _ _).symm
  | cons w ws ih =>
    rw [addWeight,ite_eq_left (valid w List.mem_cons_self)]
    rw [← ih (fun p hp => valid _ (List.mem_cons_of_mem _ hp))]
    rfl

theorem groupEvent {d : Data} (hd : d ∈ payload.data) {es} (he : es ∈ d.panels)
    {a} (ha : a ∈ es) {m} (hm : payload.bands[a.arg]? = some m)
    (drop : Bool) (r : Nat) (i : Fin 19) :
    Difference d m drop r a.pairs i.val =
      2^43 * Literal.expand drop r i.val -
        totalByIndex (coefficient d m i) a.pairs (d.base + m.rows.length) := by
  simp only [Difference,dite_eq_left i.isLt]
  rw [grouped]
  intro w hw
  obtain ⟨_,_,u,v,h,_,_,cases'⟩ := reference hd he ha hw
  have eq := Option.some.inj (h.symm.trans hm)
  subst u
  rcases cases' with ⟨small,_⟩ | ⟨large,_,hv,_⟩
  · omega
  · obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hv
    omega

#print axioms groupEvent
end Joint104.Dual
