import Unified.Joint104.ParameterShape
import Unified.Joint104.Run28

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout28 : shape Leaves.box28 box28 = true := by decide +kernel
#print axioms layout28
end Joint104.Parameter
