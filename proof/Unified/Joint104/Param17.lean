import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase17
import Unified.Joint104.Param3

-- Param17
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param17 : unpack Transform.d17 = expected box19 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d17 = unpack Transform.d3) param3
#print axioms param17
end Joint104.Literal.Cardinal
