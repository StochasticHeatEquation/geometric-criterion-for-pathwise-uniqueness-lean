import Unified.Joint104.ParameterShape
import Unified.Joint104.Run26

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout26 : shape Leaves.box26 box26 = true := by decide +kernel
#print axioms layout26
end Joint104.Parameter
