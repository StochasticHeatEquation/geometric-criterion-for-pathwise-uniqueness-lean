import Unified.Joint104.ParameterShape
import Unified.Joint104.Run30

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout30 : shape Leaves.box30 box30 = true := by decide +kernel
#print axioms layout30
end Joint104.Parameter
