import Unified.Joint104.ParameterShape
import Unified.Joint104.Run10

namespace Joint104.Parameter
open Theory01.Usage
set_option maxRecDepth 120000
set_option maxHeartbeats 300000000
theorem layout10 : shape Leaves.box10 box10 = true := by decide +kernel
#print axioms layout10
end Joint104.Parameter
