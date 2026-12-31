import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase07

-- Param7
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param7 : unpack Transform.d7 = expected box8 := by
  change unpack Transform.d7 = reference (computed (nodes 8)) (computed (nodes 8))
  rw [exact8]
  apply operandEq; decide +kernel
#print axioms param7
end Joint104.Literal.Cardinal
