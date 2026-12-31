import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase24
import Unified.Joint104.Param21

-- Param24
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param24 : unpack Transform.d24 = expected box26 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d24 = unpack Transform.d21) param21
#print axioms param24
end Joint104.Literal.Cardinal
