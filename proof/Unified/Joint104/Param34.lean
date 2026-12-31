import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase34
import Unified.Joint104.Param31

-- Param34
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param34 : unpack Transform.d34 = expected box36 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d34 = unpack Transform.d31) param31
#print axioms param34
end Joint104.Literal.Cardinal
