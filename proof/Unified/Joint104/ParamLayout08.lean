import Unified.Joint104.ParameterShape
import Unified.Joint104.Run08

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout08 : shape Leaves.box08 box08 = true := by decide +kernel
#print axioms layout08
end Joint104.Parameter
