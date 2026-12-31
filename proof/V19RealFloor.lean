import V19RealSeries2

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 8192
set_option maxHeartbeats 545000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

open Unified.Theory03 (down horner Z coeff ratio)
def tick (n : ℤ) : ℝ := (n:ℝ) / 2^224

theorem floor_q (a b : ℤ) (h : 0 < b) : ⌊(a:ℝ)/b⌋ = a/b := by
  obtain ⟨hu,hv⟩ := (Int.ediv_eq_iff_of_pos (x:=a) h).mp rfl
  have hp : (0:ℝ)<b := by exact_mod_cast h
  rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
  refine ⟨?_,?_⟩
  · exact_mod_cast hu
  · rw [add_mul,one_mul]
    exact_mod_cast hv

theorem tick_add (a b : ℤ) : tick (a+b) = tick a + tick b := by
  unfold tick
  rw [Int.cast_add,add_div]

theorem floor_mul (a b : ℤ) :
    ⌊tick a * tick b * 2^224⌋ = a*b/Fixed.S := by
  rw [←floor_q _ _ (by decide : 0 < Fixed.S)]
  congr 1
  unfold tick Fixed.S
  push_cast
  ring

theorem tick_mul (a b : ℤ) :
    down (tick a * tick b) = tick (a*b/Fixed.S) := by
  rw [down,floor_mul]
  rfl

theorem tick_coeff (j : ℕ) :
    down (coeff j) = tick (Fixed.S / (2*(j:ℤ)+1)) := by
  rw [←floor_q _ _ (by omega : 0 < 2*(j:ℤ)+1)]
  have e : coeff j * 2^224 = (Fixed.S:ℝ) / ((2*(j:ℤ)+1:ℤ):ℝ) := by
    unfold coeff Fixed.S
    push_cast
    ring
  rw [down,e]
  rfl

theorem tick_horner (a : ℤ) (n j : ℕ) (hn : j+n = 75) :
    horner down (tick a) n j = tick (logSeries a n) := by
  induction n generalizing j with
  | zero => simp [horner,logSeries,tick]
  | succ n ih =>
    rw [horner,ih (j+1) (by omega),tick_mul,tick_coeff,logSeries,tick_add]
    rw [show (149-2*(n:ℤ))=2*(j:ℤ)+1 by omega]

theorem tick_ratio (a : ℤ) (ha : Fixed.S ≤ a) :
    down (ratio (tick a)) = tick ((a-Fixed.S)*Fixed.S/(a+Fixed.S)) := by
  have h : 0 < Fixed.S := by decide
  rw [←floor_q _ _ (by omega : 0 < a+Fixed.S)]
  have e : ratio (tick a) * 2^224 = (((a-Fixed.S)*Fixed.S:ℤ):ℝ) / ((a+Fixed.S:ℤ):ℝ) := by
    unfold ratio tick Fixed.S
    push_cast
    rw [show (a:ℝ)/2^224 - 1 = ((a:ℝ)-2^224)/2^224 by ring,
      show (a:ℝ)/2^224 + 1 = ((a:ℝ)+2^224)/2^224 by ring,
      div_div_div_cancel_right₀ (by norm_num : (2:ℝ)^224 ≠ 0)]
    ring
  rw [down,e]
  rfl

def oldZ (a : ℤ) := (a-Fixed.S)*Fixed.S/(a+Fixed.S)

theorem down_integer {m : ℝ} (hm : 1 ≤ m) :
    let a := ⌊m*2^224⌋
    let z := oldZ a
    CertDown.downInt m = 2*(z * logSeries (z*z/Fixed.S) 75 / Fixed.S) := by
  have a : Fixed.S ≤ ⌊m*2^224⌋ := by
    rw [Int.le_floor]
    unfold Fixed.S
    push_cast
    have t := le_mul_of_one_le_left (by positivity : (0:ℝ)≤2^224) hm
    norm_num at t ⊢
    exact t
  have e : Z m = tick (oldZ ⌊m*2^224⌋) := tick_ratio _ a
  unfold CertDown.downInt Unified.Theory03.U
  rw [e,pow_two,tick_mul,tick_horner _ 75 0 rfl,floor_mul]

#print axioms down_integer
end V19Receipt
