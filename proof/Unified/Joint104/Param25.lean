import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase25

-- Param25
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param25 : unpack Transform.d25 = expected box27 := by
  change unpack Transform.d25 = reference (computed (nodes 7)) (computed (nodes 7))
  rw [exact7]
  apply operandEq; decide +kernel
#print axioms param25
end Joint104.Literal.Cardinal
