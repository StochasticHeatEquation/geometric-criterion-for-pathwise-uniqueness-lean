import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase15
import Unified.Joint104.Param3

-- Param15
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param15 : unpack Transform.d15 = expected box17 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d15 = unpack Transform.d3) param3
#print axioms param15
end Joint104.Literal.Cardinal
