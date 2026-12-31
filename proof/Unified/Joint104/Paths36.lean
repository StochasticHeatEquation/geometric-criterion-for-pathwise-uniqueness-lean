import Unified.Joint104.Ends
import Unified.Theory01.Use36

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths36 : verifyBox endpoints box36 = true := by decide +kernel
#print axioms paths36
end Joint104
