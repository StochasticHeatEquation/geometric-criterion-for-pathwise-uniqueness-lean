import Unified.Joint104.Ends
import Unified.Theory01.Use08

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths08 : verifyBox endpoints box08 = true := by decide +kernel
#print axioms paths08
end Joint104
