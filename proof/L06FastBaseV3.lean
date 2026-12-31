import V19RealFastStep
noncomputable section
namespace V19Receipt.L06Fast
open Joint104.Literal Joint104.Literal.Upstream
open Unified.Theory07.Grid.Lanes
set_option maxRecDepth 2048
set_option maxHeartbeats 250000
set_option profiler true

theorem unit_cast : (unit : ℤ) = Fixed.S := by norm_num [unit,Fixed.S]
attribute [local irreducible] fastTerms seriesN Fixed.S unit
theorem oldLo_zero (y : ℕ) : (fastTerms (y:ℤ) 0).lo = Fixed.S := by
  rw [fastTerms.eq_1]
  delta Fixed.one Fixed.point
  exact one_mul _
theorem oldHi_zero (y : ℕ) : (fastTerms (y:ℤ) 0).hi = Fixed.S := by
  rw [fastTerms.eq_1]
  delta Fixed.one Fixed.point
  exact one_mul _
theorem ord_zero (b : Bool) (y : ℕ) : (seriesN b y 0 : ℤ) = (unit:ℤ) := by rw [seriesN.eq_1]
#print axioms unit_cast
#print axioms oldLo_zero
#print axioms ord_zero
end V19Receipt.L06Fast
