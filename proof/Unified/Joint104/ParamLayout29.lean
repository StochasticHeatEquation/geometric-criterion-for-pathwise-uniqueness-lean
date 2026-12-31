import Unified.Joint104.ParameterShape
import Unified.Joint104.Run29

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout29 : shape Leaves.box29 box29 = true := by decide +kernel
#print axioms layout29
end Joint104.Parameter
