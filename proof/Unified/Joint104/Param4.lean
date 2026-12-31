import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase04

-- Param4
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param4 : unpack Transform.d4 = expected box5 := by
  change unpack Transform.d4 = reference (computed (nodes 7)) (computed (nodes 10))
  rw [exact7,exact10]
  apply operandEq; decide +kernel
#print axioms param4
end Joint104.Literal.Cardinal
