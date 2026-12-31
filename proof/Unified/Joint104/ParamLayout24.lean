import Unified.Joint104.ParameterShape
import Unified.Joint104.Run24

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout24 : shape Leaves.box24 box24 = true := by decide +kernel
#print axioms layout24
end Joint104.Parameter
