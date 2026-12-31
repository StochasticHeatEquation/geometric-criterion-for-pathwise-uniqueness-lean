import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase09

-- Param9
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param9 : unpack Transform.d9 = expected box11 := by
  change unpack Transform.d9 = reference (computed (nodes 10)) (computed (nodes 9))
  rw [exact9,exact10]
  apply operandEq; decide +kernel
#print axioms param9
end Joint104.Literal.Cardinal
