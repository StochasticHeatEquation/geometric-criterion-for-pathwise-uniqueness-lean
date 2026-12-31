import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase18

-- Param18
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param18 : unpack Transform.d18 = expected box20 := by
  change unpack Transform.d18 = reference (computed (nodes 8)) (computed (nodes 9))
  rw [exact8,exact9]
  apply operandEq; decide +kernel
#print axioms param18
end Joint104.Literal.Cardinal
