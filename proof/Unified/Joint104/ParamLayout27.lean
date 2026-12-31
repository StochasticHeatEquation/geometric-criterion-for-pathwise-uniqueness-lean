import Unified.Joint104.ParameterShape
import Unified.Joint104.Run27

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout27 : shape Leaves.box27 box27 = true := by decide +kernel
#print axioms layout27
end Joint104.Parameter
