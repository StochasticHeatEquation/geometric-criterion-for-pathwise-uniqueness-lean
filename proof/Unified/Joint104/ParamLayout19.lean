import Unified.Joint104.ParameterShape
import Unified.Joint104.Run19

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout19 : shape Leaves.box19 box19 = true := by decide +kernel
#print axioms layout19
end Joint104.Parameter
