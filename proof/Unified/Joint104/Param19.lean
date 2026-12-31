import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase19
import Unified.Joint104.Param3

-- Param19
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param19 : unpack Transform.d19 = expected box21 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d19 = unpack Transform.d3) param3
#print axioms param19
end Joint104.Literal.Cardinal
