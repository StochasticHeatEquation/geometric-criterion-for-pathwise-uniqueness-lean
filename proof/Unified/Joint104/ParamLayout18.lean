import Unified.Joint104.ParameterShape
import Unified.Joint104.Run18

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout18 : shape Leaves.box18 box18 = true := by decide +kernel
#print axioms layout18
end Joint104.Parameter
