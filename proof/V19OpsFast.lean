import V19RealMesh

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 1536
set_option profiler true
set_option maxHeartbeats 190000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

abbrev Holds (u : I) (x : ℝ) := inside (toGrid u) x

namespace Holds
variable {a b : I} {x y : ℝ}
theorem add (ha : Holds a x) (hb : Holds b y) : Holds (Fixed.add a b) (x+y) := add_mem (a := toGrid a) (b := toGrid b) ha hb
theorem sub (ha : Holds a x) (hb : Holds b y) : Holds (Width.delta a b) (x-y) := legacyDelta_mem (a := toGrid a) (b := toGrid b) ha hb
theorem mul (ha : Holds a x) (hb : Holds b y) : Holds (Fixed.mul a b) (x*y) := mul_mem (a:=toGrid a) (b:=toGrid b) ha hb
theorem quo (ha : Holds a x) (hb : Holds b y) (h : 0 < b.lo) :
    Holds (Fixed.divide a b) (x/y) := Unified.Theory07.Grid.Fixed.divide_mem (a:=toGrid a) (b:=toGrid b) ha hb h
theorem div (ha : Holds a x) {k : ℤ} (hk : 0 < k) :
    Holds (Fixed.divInt a k) (x/(k:ℝ)) := divInt_mem (a:=toGrid a) ha hk
theorem point (n : ℤ) : Holds (Fixed.point n) (n:ℝ) := point_mem n
theorem one : Holds Fixed.one 1 := one_mem
theorem two : Holds (Fixed.point 2) 2 := by simpa only [Int.cast_ofNat] using point 2
theorem minus : Holds (Fixed.point (-1)) (-1) := by simpa only [Int.cast_neg,Int.cast_one] using point (-1)
theorem zero : Holds (Fixed.point 0) 0 := by simpa only [Int.cast_zero] using point 0
theorem eps {a : I} (h : Holds a x)
    (d : 0 ≤ y-x ∧ y-x ≤ Unified.Theory07.Grid.Series.eps) :
    Holds (Fixed.add a ⟨0,1⟩) y := by
  have δ : Holds ⟨0,1⟩ (y-x) := by simpa [Holds,inside,Unified.Theory07.Grid.Series.eps,Old104Adapter.toI] using d
  have g := h.add δ
  rw [show x+(y-x)=y by ring] at g
  exact g
end Holds
end V19Receipt
