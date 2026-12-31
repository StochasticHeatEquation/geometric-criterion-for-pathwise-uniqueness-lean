import Unified.Joint104.ParameterShape
import Unified.Joint104.Run11

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout11 : shape Leaves.box11 box11 = true := by decide +kernel
#print axioms layout11
end Joint104.Parameter
