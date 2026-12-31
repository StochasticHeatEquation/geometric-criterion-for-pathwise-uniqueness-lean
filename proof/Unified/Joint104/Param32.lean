import Unified.Joint104.Kronecker
import Unified.Joint104.CutCase32
import Unified.Joint104.Param1

-- Param32
namespace Joint104.Literal.Cardinal
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
theorem param32 : unpack Transform.d32 = expected box34 := by
  exact Eq.trans (by apply operandEq; decide +kernel : unpack Transform.d32 = unpack Transform.d1) param1
#print axioms param32
end Joint104.Literal.Cardinal
