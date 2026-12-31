import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase22

-- Param22
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param22 : unpack Transform.d22 = expected box24 := by
  change unpack Transform.d22 = reference (computed (nodes 6)) (computed (nodes 8))
  rw [exact6,exact8]
  apply operandEq; decide +kernel
#print axioms param22
end Joint104.Literal.Cardinal
