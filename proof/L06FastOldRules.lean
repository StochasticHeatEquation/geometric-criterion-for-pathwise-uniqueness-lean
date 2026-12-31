import V19RealFastStep
noncomputable section
namespace V19Receipt.L06Fast
open Joint104.Literal Joint104.Literal.Upstream
open Unified.Theory07.Grid.Lanes
set_option maxRecDepth 2048
set_option maxHeartbeats 250000
set_option profiler true

attribute [local irreducible] fastTerms Fixed.S
theorem oldLo_succ (y n : ℕ) :
    (fastTerms (y:ℤ) (n+1)).lo =
    Fixed.S + ((fastTerms (y:ℤ) n).lo * (y:ℤ) / Fixed.S) / (42-(n:ℤ)) := by
  rw [fastTerms.eq_2]
theorem oldHi_succ (y n : ℕ) :
    (fastTerms (y:ℤ) (n+1)).hi =
    Fixed.S + Fixed.up ((fastTerms (y:ℤ) n).hi*((y:ℤ)+1)) (Fixed.S*(42-(n:ℤ))) := by
  rw [fastTerms.eq_2]
#print axioms oldLo_succ
#print axioms oldHi_succ
end V19Receipt.L06Fast
