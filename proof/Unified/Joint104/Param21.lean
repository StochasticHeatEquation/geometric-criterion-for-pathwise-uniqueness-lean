import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase21

-- Param21
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param21 : unpack Transform.d21 = expected box23 := by
  change unpack Transform.d21 = reference (computed (nodes 7)) (computed (nodes 8))
  rw [exact7,exact8]
  apply operandEq; decide +kernel
#print axioms param21
end Joint104.Literal.Cardinal
