import Unified.Joint104.ParameterShape
import Unified.Joint104.Run21

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout21 : shape Leaves.box21 box21 = true := by decide +kernel
#print axioms layout21
end Joint104.Parameter
