import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase06

-- Param6
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param6 : unpack Transform.d6 = expected box7 := by
  change unpack Transform.d6 = reference (computed (nodes 10)) (computed (nodes 12))
  rw [exact10,exact12]
  apply operandEq; decide +kernel
#print axioms param6
end Joint104.Literal.Cardinal
