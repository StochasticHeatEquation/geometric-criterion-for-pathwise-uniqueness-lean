import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase12
import Unified.Joint104.Param7

-- Param12
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param12 : unpack Transform.d12 = expected box14 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d12 = unpack Transform.d7) param7
#print axioms param12
end Joint104.Literal.Cardinal
