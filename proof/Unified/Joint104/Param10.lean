import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase10
import Unified.Joint104.Param9

-- Param10
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param10 : unpack Transform.d10 = expected box12 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d10 = unpack Transform.d9) param9
#print axioms param10
end Joint104.Literal.Cardinal
