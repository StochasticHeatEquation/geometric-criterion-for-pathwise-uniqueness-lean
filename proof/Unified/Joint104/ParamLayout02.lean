import Unified.Joint104.ParameterShape
import Unified.Joint104.Run02

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout02 : shape Leaves.box02 box02 = true := by decide +kernel
#print axioms layout02
end Joint104.Parameter
