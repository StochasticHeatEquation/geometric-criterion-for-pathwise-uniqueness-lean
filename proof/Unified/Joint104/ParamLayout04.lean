import Unified.Joint104.ParameterShape
import Unified.Joint104.Run04

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout04 : shape Leaves.box04 box04 = true := by decide +kernel
#print axioms layout04
end Joint104.Parameter
