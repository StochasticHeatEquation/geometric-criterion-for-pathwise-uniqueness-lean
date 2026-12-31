import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase13

-- Param13
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param13 : uncompressed Cut.input13 = expected box15 := by
  change uncompressed Cut.input13 = reference (computed (nodes 5)) (computed (nodes 7))
  rw [exact5,exact7]
  apply operandEq; decide +kernel
#print axioms param13
end Joint104.Literal.Cardinal
