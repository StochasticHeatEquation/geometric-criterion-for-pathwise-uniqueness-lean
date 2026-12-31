import Unified.Joint104.ParameterShape
import Unified.Joint104.Run14

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout14 : shape Leaves.box14 box14 = true := by decide +kernel
#print axioms layout14
end Joint104.Parameter
