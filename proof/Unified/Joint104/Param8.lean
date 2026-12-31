import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase08

-- Param8
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param8 : unpack Transform.d8 = expected box10 := by
  change unpack Transform.d8 = reference (computed (nodes 10)) (computed (nodes 10))
  rw [exact10]
  apply operandEq; decide +kernel
#print axioms param8
end Joint104.Literal.Cardinal
