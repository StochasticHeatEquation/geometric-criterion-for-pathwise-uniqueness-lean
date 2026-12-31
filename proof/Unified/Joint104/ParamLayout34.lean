import Unified.Joint104.ParameterShape
import Unified.Joint104.Run34

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout34 : shape Leaves.box34 box34 = true := by decide +kernel
#print axioms layout34
end Joint104.Parameter
