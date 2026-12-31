import Unified.Joint104.Ends
import Unified.Theory01.Use23

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths23 : verifyBox endpoints box23 = true := by decide +kernel
#print axioms paths23
end Joint104
