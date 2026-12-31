import Unified.Joint104.ParameterShape
import Unified.Joint104.Run20

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout20 : shape Leaves.box20 box20 = true := by decide +kernel
#print axioms layout20
end Joint104.Parameter
