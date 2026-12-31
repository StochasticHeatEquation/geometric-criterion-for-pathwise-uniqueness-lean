import Unified.Joint104.Lanes
namespace Joint104.Literal.Table
open Lanes

def shift := hi-2^51
def low := (2^52-1)*ones
def base := shift*ones

/-- x stores 60 consecutive little-endian Int64 entries. Flip each sign
bit to convert two's complement to the existing offset-binary row reader. -/
def entry (x i : Nat) := readSigned 64 (x ^^^ mask) i

def small (x : Nat) :=
  let t := x ^^^ mask
  let z := t-base
  z+base == t && z &&& low == z

def Bounded (x : Nat) := ∀ i < 60, (entry x i).natAbs < 2^52

theorem const_digit {k i} (hk : k < B) (hi' : i < 60) :
    digit (k*ones) i = k := by
  rw [digit_mul,(patterns i hi').1,Nat.mul_one]
  intro j hj
  rw [(patterns j (by omega)).1,Nat.mul_one]
  exact hk

theorem small_sound (x) (h : small x = true) : Bounded x := by
  let t := x ^^^ mask
  let z := t-base
  have q : z+base = t ∧ z &&& low = z := by simpa only [small,Bool.and_eq_true,beq_iff_eq] using h
  have lim (j) (hj : j < 60) : digit z j < 2^52 := by
    rw [←q.2,digit_and,low,const_digit (k:=2^52-1) (by decide) hj]
    exact Nat.and_lt_two_pow _ (by decide)
  intro i hi'
  have eq : digit t i = digit z i + shift := by
    rw [←q.1,digit_add,base,const_digit (k:=shift) (by decide) hi']
    intro j hj
    rw [base,const_digit (k:=shift) (by decide) (by omega)]
    have m := lim j (by omega)
    unfold shift hi B
    omega
  have m := lim i hi'
  unfold entry readSigned
  rw [←digit_shift]
  change ((digit t i : Int) - (hi : Int)).natAbs < 2^52
  unfold shift hi at *
  omega

def panelTest (xs : List Nat) := check xs small 1812
def ValidPanel (xs : List Nat) :=
  xs.length = 1812 ∧ ∀ x ∈ xs, Bounded x

theorem panel_sound {xs} (h : panelTest xs = true) : ValidPanel xs := sound small_sound h

def atIndex (xs : List Nat) (i : Nat) := entry (xs[i/60]?.getD 0) (i%60)
theorem every {xs} (h : ValidPanel xs) (i : Nat) (hi' : i < 108680) :
    (atIndex xs i).natAbs < 2^52 := by
  have l : i/60 < xs.length := by rw [h.1]; omega
  simp only [atIndex,List.getElem?_eq_getElem l,Option.getD_some]
  exact h.2 _ (List.getElem_mem l) _ (Nat.mod_lt _ (by decide))

#print axioms every
#print axioms small_sound
end Joint104.Literal.Table
