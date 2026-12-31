import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase29

-- Param29
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param29 : unpack Transform.d29 = expected box31 := by
  change unpack Transform.d29 = reference (computed (nodes 8)) (computed (nodes 7))
  rw [exact7,exact8]
  apply operandEq; decide +kernel
#print axioms param29
end Joint104.Literal.Cardinal
