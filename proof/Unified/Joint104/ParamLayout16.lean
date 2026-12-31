import Unified.Joint104.ParameterShape
import Unified.Joint104.Run16

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout16 : shape Leaves.box16 box16 = true := by decide +kernel
#print axioms layout16
end Joint104.Parameter
