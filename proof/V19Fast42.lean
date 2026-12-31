import V19RealFastStep

namespace V19Receipt
open Joint104.Literal.Upstream Unified.Theory07.Grid.Lanes
set_option exponentiation.threshold 512
/-- The only integer recurrence identity needed for W and U.
    The deliberately enlarged upper mantissa is y + 1. -/
def Fast42 : Prop :=
  ∀ y : ℕ, (fastTerms (y:ℤ) 42).lo = (seriesN false y 42:ℤ) ∧
           (fastTerms (y:ℤ) 42).hi = (seriesN true (y+1) 42:ℤ)
#print Fast42
#print axioms Fast42
end V19Receipt
