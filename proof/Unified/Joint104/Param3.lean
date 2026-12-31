import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase03

-- Param3
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param3 : unpack Transform.d3 = expected box4 := by
  change unpack Transform.d3 = reference (computed (nodes 7)) (computed (nodes 9))
  rw [exact7,exact9]
  apply operandEq; decide +kernel
#print axioms param3
end Joint104.Literal.Cardinal
