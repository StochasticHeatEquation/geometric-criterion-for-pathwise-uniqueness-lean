import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase23
import Unified.Joint104.Param21

-- Param23
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param23 : unpack Transform.d23 = expected box25 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d23 = unpack Transform.d21) param21
#print axioms param23
end Joint104.Literal.Cardinal
