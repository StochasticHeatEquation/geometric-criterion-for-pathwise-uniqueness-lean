import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase20
import Unified.Joint104.Param7

-- Param20
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param20 : unpack Transform.d20 = expected box22 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d20 = unpack Transform.d7) param7
#print axioms param20
end Joint104.Literal.Cardinal
