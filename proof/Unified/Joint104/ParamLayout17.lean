import Unified.Joint104.ParameterShape
import Unified.Joint104.Run17

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout17 : shape Leaves.box17 box17 = true := by decide +kernel
#print axioms layout17
end Joint104.Parameter
