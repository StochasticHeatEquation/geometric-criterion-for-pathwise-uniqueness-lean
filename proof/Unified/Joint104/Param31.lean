import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase31

-- Param31
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param31 : unpack Transform.d31 = expected box33 := by
  change unpack Transform.d31 = reference (computed (nodes 6)) (computed (nodes 6))
  rw [exact6]
  apply operandEq; decide +kernel
#print axioms param31
end Joint104.Literal.Cardinal
