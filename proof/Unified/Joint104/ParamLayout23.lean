import Unified.Joint104.ParameterShape
import Unified.Joint104.Run23

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout23 : shape Leaves.box23 box23 = true := by decide +kernel
#print axioms layout23
end Joint104.Parameter
