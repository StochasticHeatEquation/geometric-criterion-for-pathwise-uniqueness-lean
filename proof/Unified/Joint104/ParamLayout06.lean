import Unified.Joint104.ParameterShape
import Unified.Joint104.Run06

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout06 : shape Leaves.box06 box06 = true := by decide +kernel
#print axioms layout06
end Joint104.Parameter
