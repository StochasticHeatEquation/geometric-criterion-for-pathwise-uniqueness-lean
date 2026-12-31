import Unified.Joint104.ParameterShape
import Unified.Joint104.Run01

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout01 : shape Leaves.box01 box01 = true := by decide +kernel
#print axioms layout01
end Joint104.Parameter
