import Unified.Joint104.ParameterShape
import Unified.Joint104.Run22

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout22 : shape Leaves.box22 box22 = true := by decide +kernel
#print axioms layout22
end Joint104.Parameter
