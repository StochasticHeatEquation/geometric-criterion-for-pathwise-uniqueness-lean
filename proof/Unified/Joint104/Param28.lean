import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase28
import Unified.Joint104.Param25

-- Param28
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param28 : unpack Transform.d28 = expected box30 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d28 = unpack Transform.d25) param25
#print axioms param28
end Joint104.Literal.Cardinal
