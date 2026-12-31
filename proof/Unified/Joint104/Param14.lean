import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase14

-- Param14
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param14 : unpack Transform.d14 = expected box16 := by
  change unpack Transform.d14 = reference (computed (nodes 8)) (computed (nodes 12))
  rw [exact8,exact12]
  apply operandEq; decide +kernel
#print axioms param14
end Joint104.Literal.Cardinal
