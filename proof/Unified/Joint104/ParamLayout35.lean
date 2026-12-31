import Unified.Joint104.ParameterShape
import Unified.Joint104.Run35

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout35 : shape Leaves.box35 box35 = true := by decide +kernel
#print axioms layout35
end Joint104.Parameter
