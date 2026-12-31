import Unified.Joint104.ParameterShape
import Unified.Joint104.Run12

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout12 : shape Leaves.box12 box12 = true := by decide +kernel
#print axioms layout12
end Joint104.Parameter
