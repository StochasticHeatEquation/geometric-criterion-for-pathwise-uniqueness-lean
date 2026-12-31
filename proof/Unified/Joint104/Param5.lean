import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase05
import Unified.Joint104.Param3

-- Param5
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param5 : unpack Transform.d5 = expected box6 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d5 = unpack Transform.d3) param3
#print axioms param5
end Joint104.Literal.Cardinal
