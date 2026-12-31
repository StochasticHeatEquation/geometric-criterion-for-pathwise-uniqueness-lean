import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase30
import Unified.Joint104.Param25

-- Param30
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param30 : unpack Transform.d30 = expected box32 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d30 = unpack Transform.d25) param25
#print axioms param30
end Joint104.Literal.Cardinal
