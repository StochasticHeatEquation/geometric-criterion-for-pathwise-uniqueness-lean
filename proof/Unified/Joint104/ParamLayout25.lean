import Unified.Joint104.ParameterShape
import Unified.Joint104.Run25

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout25 : shape Leaves.box25 box25 = true := by decide +kernel
#print axioms layout25
end Joint104.Parameter
