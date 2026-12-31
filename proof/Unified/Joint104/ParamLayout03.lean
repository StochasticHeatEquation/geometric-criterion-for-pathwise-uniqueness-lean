import Unified.Joint104.ParameterShape
import Unified.Joint104.Run03

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout03 : shape Leaves.box03 box03 = true := by decide +kernel
#print axioms layout03
end Joint104.Parameter
