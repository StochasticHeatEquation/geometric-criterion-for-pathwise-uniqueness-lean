import Unified.Joint104.ParameterShape
import Unified.Joint104.Run13

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout13 : shape Leaves.box13 box13 = true := by decide +kernel
#print axioms layout13
end Joint104.Parameter
