import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase01

-- Param1
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param1 : unpack Transform.d1 = expected box2 := by
  change unpack Transform.d1 = reference (computed (nodes 7)) (computed (nodes 6))
  rw [exact6,exact7]
  apply operandEq; decide +kernel
#print axioms param1
end Joint104.Literal.Cardinal
