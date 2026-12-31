import Unified.Joint104.ParameterShape
import Unified.Joint104.Run33

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout33 : shape Leaves.box33 box33 = true := by decide +kernel
#print axioms layout33
end Joint104.Parameter
