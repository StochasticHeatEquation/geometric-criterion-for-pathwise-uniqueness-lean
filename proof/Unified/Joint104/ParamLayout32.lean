import Unified.Joint104.ParameterShape
import Unified.Joint104.Run32

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout32 : shape Leaves.box32 box32 = true := by decide +kernel
#print axioms layout32
end Joint104.Parameter
