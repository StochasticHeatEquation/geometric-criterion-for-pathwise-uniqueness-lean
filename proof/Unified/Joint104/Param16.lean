import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase16
import Unified.Joint104.Param4

-- Param16
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param16 : unpack Transform.d16 = expected box18 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d16 = unpack Transform.d4) param4
#print axioms param16
end Joint104.Literal.Cardinal
