import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase27
import Unified.Joint104.Param0

-- Param27
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param27 : unpack Transform.d27 = expected box29 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d27 = uncompressed Cut.input0) param0
#print axioms param27
end Joint104.Literal.Cardinal
