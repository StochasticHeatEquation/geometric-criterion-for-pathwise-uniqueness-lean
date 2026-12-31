import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase33
import Unified.Joint104.Param22

-- Param33
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param33 : unpack Transform.d33 = expected box35 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d33 = unpack Transform.d22) param22
#print axioms param33
end Joint104.Literal.Cardinal
