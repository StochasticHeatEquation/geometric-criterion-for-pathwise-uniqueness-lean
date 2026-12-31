import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase11

-- Param11
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param11 : unpack Transform.d11 = expected box13 := by
  change unpack Transform.d11 = reference (computed (nodes 9)) (computed (nodes 9))
  rw [exact9]
  apply operandEq; decide +kernel
#print axioms param11
end Joint104.Literal.Cardinal
