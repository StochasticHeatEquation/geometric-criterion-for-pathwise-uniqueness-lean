import Unified.Joint104.ParameterShape
import Unified.Joint104.Run36

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout36 : shape Leaves.box36 box36 = true := by decide +kernel
#print axioms layout36
end Joint104.Parameter
