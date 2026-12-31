import V19RealExp2

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 1024
set_option maxHeartbeats 110000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

open Unified.Theory07.Grid.Lanes
open Unified.Theory07.Grid.Fixed (scaled scale_pos ends ordered)

set_option profiler true
theorem fast_step_lo (a y k : ℕ) :
    ((a:ℤ)*y/Fixed.S)/k = ((a*y/(k*unit):ℕ):ℤ) := by
  rw [mul_comm k,← Nat.div_div_eq_div_mul,Int.natCast_ediv,Int.natCast_ediv,Int.natCast_mul]
  rfl

theorem fast_step_hi (a y k : ℕ) (hk : 0 < k) :
    Fixed.up ((a:ℤ)*((y:ℤ)+1)) (Fixed.S*k) = (ceilQ (a*(y+1)) (k*unit):ℤ) := by
  rw [mul_comm k]
  change _ = ((ceilings (a*(y+1)) (unit*k)):ℤ)
  rw [cast_ceilings _ _ (Nat.mul_pos (by decide : 0 < unit) hk)]
  push_cast
  rfl


#print axioms fast_step_hi
end V19Receipt
