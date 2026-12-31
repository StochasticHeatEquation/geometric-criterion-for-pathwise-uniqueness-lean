import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase26
import Unified.Joint104.Param25

-- Param26
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param26 : unpack Transform.d26 = expected box28 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d26 = unpack Transform.d25) param25
#print axioms param26
end Joint104.Literal.Cardinal
