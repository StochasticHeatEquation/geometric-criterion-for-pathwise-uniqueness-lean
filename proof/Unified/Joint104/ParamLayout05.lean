import Unified.Joint104.ParameterShape
import Unified.Joint104.Run05

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout05 : shape Leaves.box05 box05 = true := by decide +kernel
#print axioms layout05
end Joint104.Parameter
