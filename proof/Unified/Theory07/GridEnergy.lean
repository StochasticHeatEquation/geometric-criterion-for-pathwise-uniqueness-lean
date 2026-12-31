import Unified.Theory07.GridAtan
import Unified.Theory07.PerturbRows

namespace Unified.Theory07.Grid
open Fixed
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/- Single-row decoder from Theory01.Support via Theory02.FifthDecoder 278e7189e. -/
abbrev Dense := Vector Int 19

def symbol (n : Nat) : Option Nat :=
  if 48 ≤ n ∧ n ≤ 57 then some (n-48)
  else if 65 ≤ n ∧ n ≤ 90 then some (n-65+10)
  else if 97 ≤ n ∧ n ≤ 122 then some (n-97+36)
  else none

def unpack : List Char → Nat → Nat → Option (List Nat)
  | [], _, m => if m = 1 then some [] else none
  | c::cs, v, m => do
    let i ← symbol c.toNat
    let w := v + (i%31)*m
    if i < 31 then return w :: (← unpack cs 0 1)
    else unpack cs w (m*31)

def sparse : List Nat → List Nat → Dense → Option Dense
  | [], _, v => some v
  | j::z::zs, seen, v =>
    if h : j < 19 then
      if j ∈ seen then none
      else
        let t := Int.ofNat (z/2)
        sparse zs (j::seen) (v.set j (if z%2 = 0 then t else -t-1) h)
    else none
  | [_], _, _ => none

def decodeRow (s : String) : Option Dense := do
  let n :: zs ← unpack s.toList 0 1 | none
  if zs.length = 2*n then sparse zs [] (Vector.replicate 19 0)
  else none


abbrev Columns := Fin 19 → Interval

def below (t : ℤ) (v : Dense) (c : Columns) : Bool :=
  decide (0 < t ∧ ∀ i : Fin 19, v[i]*S ≤ t*(c i).lo)

theorem below_sound {t : ℤ} {v : Dense} {c : Columns} (h : below t v c = true)
    (i : Fin 19) : (v[i]:ℝ) ≤ t*((c i).lo/(S:ℝ)) := by
  simp only [below,decide_eq_true_eq] at h
  rw [← mul_div_assoc,le_div_iff₀ scale_pos]
  exact_mod_cast h.2 i

theorem transfer {t : ℤ} {v : Dense} {c : Columns} {Y m : SupportRow}
    (h : below t v c = true) (hc : ∀ i, inside (c i) (m i))
    (hy : ∀ i, 0 ≤ Y i) (hm : (∑ i, m i * Y i) ≤ 0) :
    (∑ i : Fin 19, (v[i]:ℝ) * Y i) ≤ 0 := by
  have ht : (0:ℝ) < t := by
    simp only [below,decide_eq_true_eq] at h
    exact_mod_cast h.1
  refine le_trans (b := (t:ℝ) * ∑ i, m i * Y i) ?_ (mul_nonpos_of_nonneg_of_nonpos ht.le hm)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((below_sound h i).trans
    (mul_le_mul_of_nonneg_left (ends (hc i)).1 ht.le)) (hy i)

def bval (k : ℤ) : Interval := rat k 100
def len := rat 119 100
def common (b : Interval) := add one (mul b b)
def denM (b : Interval) := add one (divide (sub piGrid (atanGrid b)) b)
def gridM (b : Interval) := divide (divide (mul b b) (common b)) (denM b)
def gridS (b : Interval) := divide (divide (point 2) len) (common b)
def admissible (b : Interval) : Bool :=
  okAtan b && decide (0 < b.lo ∧ 0 < (common b).lo ∧ 0 < (denM b).lo)

theorem inside_pos {a : Interval} {x : ℝ} (ha : inside a x) (hp : 0 < a.lo) : 0 < x :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast hp) scale_pos) (ends ha).1

theorem coeff_mem {a : Interval} {b : ℝ} (ha : inside a b) (ok : admissible a = true) :
    0 < b ∧ inside (gridS a) (testS b) ∧ inside (gridM a) (testM b) := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ho,hp,hc,hd⟩ := ok
  have hl : inside len (119/100) := by
    simpa [len] using rat_mem 119 (by decide : (0:ℤ) < 100)
  have ht : inside (point 2) 2 := by simpa using point_mem 2
  have hh := add_mem one_mem (mul_mem ha ha)
  have hu := add_mem one_mem (divide_mem (sub_mem piGrid_mem (atanGrid_mem ha ho)) ha hp)
  simp only [testS,testM,pow_two]
  exact ⟨inside_pos ha hp,divide_mem (divide_mem ht hl (by decide)) hh hc,
    divide_mem (divide_mem (mul_mem ha ha) hh hc) hu hd⟩

def atCol (k : Fin 19) (a : Interval) (i : Fin 19) : Interval :=
  if k = i then a else point 0

theorem atCol_mem {a : Interval} {x : ℝ} (h : inside a x) (k i : Fin 19) :
    inside (atCol k a i) (slot k x i) := by
  unfold atCol slot
  split
  · exact h
  · simpa using point_mem 0

def sharpGrid (a : Interval) : Columns := fun i =>
  sub (sub (atCol 6 one i) (atCol 5 (gridS a) i)) (atCol 0 (gridM a) i)

theorem sharp_mem {a : Interval} {b : ℝ} (ha : inside a b) (ok : admissible a = true)
    (i : Fin 19) : inside (sharpGrid a i) (energyRow b i) := by
  obtain ⟨_,hs,hm⟩ := coeff_mem ha ok
  exact sub_mem (sub_mem (atCol_mem one_mem 6 i) (atCol_mem hs 5 i)) (atCol_mem hm 0 i)

def sharpCheck (k : ℤ) (s : String) : Bool :=
  admissible (bval k) && decide (0 < (sharpGrid (bval k) 6).lo) &&
    match decodeRow s with
    | none => false
    | some v => below (2^41) v (sharpGrid (bval k))

theorem sharp_valid {k : ℤ} {s : String} (h : sharpCheck k s = true)
    {n : ℝ → ℝ} {Y : SupportRow} (hn : Density n) (hy : ∀ i, 0 ≤ Y i)
    (h0 : Y 0 = 1) (h5 : Y 5 = diag n) (h6 : Y 6 = interaction (119/100) n n) :
    ∃ v, decodeRow s = some v ∧ below (2^41) v (sharpGrid (bval k)) = true ∧
      (∑ i : Fin 19, (v[i]:ℝ) * Y i) ≤ 0 := by
  simp only [sharpCheck,Bool.and_eq_true] at h
  have ha : inside (bval k) ((k:ℝ)/100) := by
    simpa [bval] using rat_mem k (by decide : (0:ℤ) < 100)
  have hb := (coeff_mem ha h.1.1).1
  obtain ⟨⟨ok,_⟩,hc⟩ := h
  cases he : decodeRow s with
  | none => simp [he] at hc
  | some v =>
    rw [he] at hc
    exact ⟨v,rfl,hc,transfer hc (sharp_mem ha ok) hy (energyRow_valid hb hn h0 h5 h6)⟩

def firstSharp := "30VhubldoL5Zzjffrbm46ZWpfdlvZ5"
theorem sharp220 : sharpCheck 95 firstSharp = true := by decide +kernel

#print axioms coeff_mem
#print axioms transfer
#print axioms sharp_valid
#print axioms sharp220
end Unified.Theory07.Grid
