import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase00

-- Param0
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param0 : uncompressed Cut.input0 = expected box1 := by
  change uncompressed Cut.input0 = reference (computed (nodes 6)) (computed (nodes 7))
  rw [exact6,exact7]
  apply operandEq; decide +kernel
#print axioms param0
end Joint104.Literal.Cardinal
