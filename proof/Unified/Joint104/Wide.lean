import Std
-- Carry lemmas from Dot 234891fdba, specialized to 160 bits.
namespace Joint104.Wide

def B : Nat := 2^160
def digit (x i : Nat) := x / B^i % B

theorem nextDigit (x i : Nat) : digit x (i+1) = digit (x/B) i := by
  unfold digit
  rw [Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem digit_add (x y i : Nat)
    (h : ∀ j ≤ i, digit x j + digit y j < B) :
    digit (x+y) i = digit x i + digit y i := by
  have lo := h 0 (Nat.zero_le _)
  simp only [digit, Nat.pow_zero, Nat.div_one] at lo
  induction i generalizing x y with
  | zero =>
    simp only [digit, Nat.pow_zero, Nat.div_one, Nat.add_mod x y, Nat.mod_eq_of_lt lo]
  | succ i ih =>
    have split : (x+y)/B = x/B + y/B := by
      have hx := Nat.mod_add_div x B
      have hy := Nat.mod_add_div y B
      have eq : x+y = (x%B+y%B)+B*(x/B+y/B) := by rw [Nat.mul_add]; omega
      rw [eq, Nat.add_mul_div_left _ _ (by decide : 0 < B), Nat.div_eq_of_lt lo, Nat.zero_add]
    rw [nextDigit, split, nextDigit, nextDigit]
    have hh : ∀ j ≤ i, digit (x/B) j + digit (y/B) j < B := by
      intro j hj
      rw [← nextDigit, ← nextDigit]
      exact h _ (by omega)
    apply ih _ _ hh
    simpa only [digit, Nat.pow_zero, Nat.div_one] using hh 0 (Nat.zero_le _)

theorem digit_mul (x n i : Nat) (h : ∀ j ≤ i, n * digit x j < B) :
    digit (n*x) i = n * digit x i := by
  induction n generalizing i with
  | zero => simp [digit]
  | succ n ih =>
    have h' (j) (hj : j ≤ i) : n * digit x j < B := by
      have m := h j hj
      rw [Nat.succ_mul] at m
      omega
    rw [Nat.succ_mul, Nat.succ_mul, digit_add, ih i h']
    intro j hj
    have m := h j hj
    rw [Nat.succ_mul] at m
    rw [ih j (fun k hk => h' k (by omega))]
    exact m


abbrev Term := Nat × Nat

def weight : List Term → Nat
  | [] => 0
  | p::ps => p.2 + weight ps

def packed : List Term → Nat
  | [] => 0
  | p::ps => p.2*p.1 + packed ps

def col (z i : Nat) : Int := (digit z i : Int) - 2^95

def weighted (i : Nat) : List Term → Int
  | [] => 0
  | p::ps => (p.2 : Int)*col p.1 i + weighted i ps

def component (ps : List Term) (i : Nat) : Int :=
  (digit (packed ps) i : Int) - (weight ps : Int)*2^95

def Fits (z : Nat) := ∀ i < 19, digit z i < 2^96

theorem safe {ps : List Term} (h : ∀ p ∈ ps, Fits p.1) (small : weight ps < 2^64)
    (i : Nat) (hi : i < 19) :
    digit (packed ps) i ≤ weight ps * 2^96 ∧ component ps i = weighted i ps := by
  induction ps generalizing i with
  | nil => simp [weight,packed,component,weighted,digit]
  | cons p ps ih =>
    rw [weight] at small
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega)
    have safeAt (j : Nat) (hj : j < 19) :
        p.2 * digit p.1 j + digit (packed ps) j ≤ (p.2 + weight ps) * 2^96 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_of_lt (h p (by simp) _ hj)))
        (ht j hj).1
    have short (j : Nat) (hj : j < 19) :
        p.2 * digit p.1 j + digit (packed ps) j < B :=
      Nat.lt_of_le_of_lt (safeAt j hj)
        (Nat.mul_lt_mul_of_pos_right small (by decide : 0 < 2^96))
    have mul (j : Nat) (hj : j < 19) :
        digit (p.2*p.1) j = p.2 * digit p.1 j := by
      apply digit_mul
      intro k hk
      have := short k (by omega)
      omega
    have a : digit (packed (p::ps)) i =
        p.2 * digit p.1 i + digit (packed ps) i := by
      rw [packed,digit_add,mul i hi]
      intro j hj
      rw [mul j (by omega)]
      exact short j (by omega)
    constructor
    · rw [a,weight]; exact safeAt _ hi
    · rw [weighted,← (ht i hi).2]
      unfold component col
      rw [a,weight,Int.natCast_add,Int.natCast_mul,Int.natCast_add,
        Int.add_mul,Int.mul_sub]
      omega

#print axioms safe
end Joint104.Wide
