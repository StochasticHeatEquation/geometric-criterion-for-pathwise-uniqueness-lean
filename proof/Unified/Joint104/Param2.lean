import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase02
import Unified.Joint104.Param0

-- Param2
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param2 : unpack Transform.d2 = expected box3 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d2 = uncompressed Cut.input0) param0
#print axioms param2
end Joint104.Literal.Cardinal
