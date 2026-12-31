import Unified.Joint104.ParameterShape
import Unified.Joint104.Run07

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout07 : shape Leaves.box07 box07 = true := by decide +kernel
#print axioms layout07
end Joint104.Parameter
